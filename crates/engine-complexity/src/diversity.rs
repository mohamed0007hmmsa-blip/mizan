//! Generator diversity: entropy, coverage, concentration,
//! duplicates/rejection, structural similarity and held-out
//! parameter combinations, measured on any batch of tasks, plus
//! a stratified batch generator that improves diversity without
//! relaxing any issuing privilege.
//!
//! Why this exists (measured 2026-12-18, seeds 0..240, default
//! `generate_propagation_task` options): the naive default path
//! issued 240/240 tasks but only 225 distinct exact tasks
//! (6.25% duplicates across different seeds), 100% one shape
//! (`rectangle_solid`), 100% one size (13x13), only 2 of the 6
//! propagation families, 6 of 11 rule kinds, 4 of 8 colours and
//! 4 of 8 symbols, with mean pairwise occupancy Jaccard 0.565
//! and 1.91% of pairs above 0.9. Fresh seeds alone therefore do
//! NOT imply fresh tasks: diversity must be measured and
//! enforced, not assumed from seed count. The battery layer in
//! the CLI already stratifies its own grid; this module is the
//! reusable measurement + enforcement layer below it, usable on
//! any `&[Task]` however produced.
//!
//! Privileges preserved (never traded for diversity): a task
//! enters a diverse batch only through
//! `generate_propagation_task`, i.e. only when propagation
//! proved exactly one satisfying drawing, and the batch gate
//! re-checks `unique`, the propagation method tag,
//! `position_rule_fraction < 0.5`, at least
//! [`MIN_FILLED_CELLS`] filled cells and
//! `validate_task_complete`. A stratum that cannot produce such
//! a task is reported as failed/shortfall; the sampler never
//! substitutes an unproven or degenerate task to fill a quota.
//!
//! Rule-kind coverage (2026-12-19): propagation candidates emit
//! only 8 of the 11 rule kinds -- never `percentage`, `mixed` or
//! `adjacency_require` -- so a stratified batch capped at 8/11.
//! The batch now requests `extra_rule_kinds` by default: those
//! kinds are derived non-vacuously from the ideal (exact
//! percentages only; `mixed` only where two values of a target
//! are used, so never in single content; `adjacency_require`
//! only where every first-side cell really has the neighbour)
//! and substituted for redundant `count` rules. The default
//! generator path is unchanged. Disclosure: `percentage`/`mixed`
//! have no propagator and `adjacency_require` is not needed by
//! the proof, so this closes prompt/scoring coverage, not proof
//! load; uniqueness still follows from the propagated subset
//! plus the final all-rules check, and the example measures how
//! often removing the extra kinds still proves (redundancy,
//! reported, not hidden). See `DIVERSITY.md`.
//!
//! Definitions (fixed, so numbers are comparable across runs):
//! * exact fingerprint: size, shape, mode, palettes, sorted
//!   rules with parameters, ideal rows. Provenance (task id,
//!   seed, description, prompt) is excluded, so the same task
//!   reached from two seeds is a duplicate.
//! * structural fingerprint: shape, size, rule-kind multiset,
//!   distinct colours/symbols used, filled-cell count.
//! * parameter combination: family (or shape when the family
//!   is not recoverable), size, rule-kind set, palette sizes,
//!   mode. Held-out combinations are combinations reserved by
//!   a deterministic hash partition; leakage is a held-out
//!   combination appearing in the issued set.
//! * entropy is Shannon entropy in bits; effective categories
//!   is `2^H`; concentration is the Herfindahl index (HHI,
//!   sum of squared shares) plus the largest share. Coverage
//!   is observed categories over the known universe where one
//!   exists (rule kinds, shapes, colours, symbols, families).
//! * similarity of two tasks is the mean of occupancy Jaccard,
//!   exact-content agreement over the union of filled cells,
//!   and rule-kind multiset Jaccard, each in `[0, 1]`.
//!
//! Std only, deterministic: same input, same report; same
//! options and seed, same batch.

use engine_core::blocks::{COLORS, SYMBOLS};
use engine_core::program::{Task, RULE_KINDS, SHAPE_KINDS};
use engine_generation::drawing::{
    generate_propagation_task, PropagationOptions, MIN_FILLED_CELLS, PROPAGATION_FAMILIES,
};
use engine_verify::verify::validate_task_complete;
use std::collections::{BTreeMap, BTreeSet};

/// Pairwise similarity is computed exactly up to this many
/// pairs; above it a deterministic stride sample of pairs is
/// used and `pairs_compared` in the report says how many.
pub const MAX_EXACT_PAIRS: usize = 200_000;

/// Shannon entropy in bits of a count distribution. Zero
/// counts contribute nothing; an empty/all-zero distribution
/// has entropy 0 by documented mathematical convention of
/// this pure function only -- that 0 is NOT evidence of a
/// measured single-category distribution. Report-layer
/// callers must use [`Distribution`] (which reports
/// `no_data`/NaN on zero observations), never this raw 0.
pub fn shannon_entropy_bits(counts: &[usize]) -> f64 {
    // f64 total: hand-built huge counts cannot overflow-panic.
    let total: f64 = counts.iter().map(|&c| c as f64).sum();
    if total == 0.0 {
        return 0.0;
    }
    let entropy: f64 = counts
        .iter()
        .filter(|&&c| c > 0)
        .map(|&c| {
            let p = c as f64 / total;
            -p * p.log2()
        })
        .sum();
    // Normalise -0.0 (single-category distribution) to 0.0.
    if entropy == 0.0 {
        0.0
    } else {
        entropy
    }
}

/// Herfindahl concentration index: sum of squared shares, in
/// `[1/k, 1]` for `k` non-empty categories (1 = all mass in
/// one category). Empty distribution: 0 by the same documented
/// pure-function convention as [`shannon_entropy_bits`] --
/// not evidence; [`Distribution`] reports `no_data`/NaN.
pub fn herfindahl(counts: &[usize]) -> f64 {
    let total: f64 = counts.iter().map(|&c| c as f64).sum();
    if total == 0.0 {
        return 0.0;
    }
    counts
        .iter()
        .map(|&c| {
            let p = c as f64 / total;
            p * p
        })
        .sum()
}

/// One measured categorical distribution.
///
/// Empty-evidence rule (2026-12-20): with zero observations
/// `no_data` is true and every derived statistic below is
/// `NaN`, never a numeric default -- entropy 0 / effective
/// categories 1 / HHI 0 read as a measured single-category
/// distribution, which zero observations do not establish.
/// (`coverage` stays factual: 0 categories observed of a
/// known universe.) The fields stay `f64` because existing
/// callers read and compare them directly; `no_data` plus
/// the summary wording carry the explicit absence, matching
/// the codebase's `no_data`/null reporting pattern.
#[derive(Clone, Debug, PartialEq)]
pub struct Distribution {
    /// `(category, count)` pairs, sorted by category.
    pub counts: Vec<(String, usize)>,
    /// Total observations.
    pub total: usize,
    /// True iff `total == 0`: no observations, statistics
    /// below are `NaN` (undefined), not zero.
    pub no_data: bool,
    /// Shannon entropy in bits (`NaN` iff `no_data`).
    pub entropy_bits: f64,
    /// Entropy over `log2(universe)` when a universe is known,
    /// else over `log2(observed categories)`; 0 for a measured
    /// single category (entropy itself is then the minimum 0,
    /// so 0 is the measured value, not an empty default),
    /// `NaN` iff `no_data`.
    pub normalized_entropy: f64,
    /// Effective number of categories, `2^H` (`NaN` iff
    /// `no_data`).
    pub effective_categories: f64,
    /// Herfindahl concentration index (`NaN` iff `no_data`).
    pub hhi: f64,
    /// Largest category share in `[0, 1]` (`NaN` iff
    /// `no_data`).
    pub max_share: f64,
    /// Largest category, if any observation exists.
    pub top: Option<String>,
    /// Observed categories over universe size, when known.
    pub coverage: Option<f64>,
    /// Universe size, when known.
    pub universe_size: Option<usize>,
}

/// Summary number rendering at fixed precision: finite values
/// keep their exact formatted form; non-finite (empty/corrupt
/// evidence) renders the explicit `no_data` marker, never bare
/// `NaN`/`inf`.
fn summary_f64(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:.prec$}")
    } else {
        "no_data".to_string()
    }
}
fn summary_f64_signed(x: f64, prec: usize) -> String {
    if x.is_finite() {
        format!("{x:+.prec$}")
    } else {
        "no_data".to_string()
    }
}

impl Distribution {
    /// Observed distinct categories.
    pub fn observed(&self) -> usize {
        self.counts.iter().filter(|(_, c)| *c > 0).count()
    }

    /// Derived statistics as `Option`: `None` iff `no_data`,
    /// so new callers cannot read an empty statistic as 0/1.
    pub fn entropy_bits_opt(&self) -> Option<f64> {
        if self.no_data || !self.entropy_bits.is_finite() {
            None
        } else {
            Some(self.entropy_bits)
        }
    }
    /// See [`Distribution::entropy_bits_opt`].
    pub fn normalized_entropy_opt(&self) -> Option<f64> {
        if self.no_data || !self.normalized_entropy.is_finite() {
            None
        } else {
            Some(self.normalized_entropy)
        }
    }
    /// See [`Distribution::entropy_bits_opt`].
    pub fn effective_categories_opt(&self) -> Option<f64> {
        if self.no_data || !self.effective_categories.is_finite() {
            None
        } else {
            Some(self.effective_categories)
        }
    }
    /// See [`Distribution::entropy_bits_opt`].
    pub fn hhi_opt(&self) -> Option<f64> {
        if self.no_data || !self.hhi.is_finite() {
            None
        } else {
            Some(self.hhi)
        }
    }
    /// See [`Distribution::entropy_bits_opt`].
    pub fn max_share_opt(&self) -> Option<f64> {
        if self.no_data || !self.max_share.is_finite() {
            None
        } else {
            Some(self.max_share)
        }
    }

    /// One-line summary: `H=..b eff=.. hhi=.. max=.. cov=..`,
    /// or an explicit `no_data` line when nothing was observed.
    pub fn summary(&self) -> String {
        if self.no_data {
            return format!(
                "no_data observed=0{}",
                match (self.coverage, self.universe_size) {
                    (Some(cov), Some(u)) => format!("/{u} cov={}", summary_f64(cov, 3)),
                    _ => String::new(),
                }
            );
        }
        format!(
            "H={}b eff={} hhi={} max_share={} observed={}{}",
            summary_f64(self.entropy_bits, 3),
            summary_f64(self.effective_categories, 2),
            summary_f64(self.hhi, 3),
            summary_f64(self.max_share, 3),
            self.observed(),
            match (self.coverage, self.universe_size) {
                (Some(cov), Some(u)) => format!("/{u} cov={}", summary_f64(cov, 3)),
                _ => String::new(),
            }
        )
    }
}

fn distribution(counts: BTreeMap<String, usize>, universe: Option<usize>) -> Distribution {
    let counts: Vec<(String, usize)> = counts.into_iter().filter(|(_, c)| *c > 0).collect();
    let values: Vec<usize> = counts.iter().map(|(_, c)| *c).collect();
    let total: usize = values.iter().fold(0usize, |a, &c| a.saturating_add(c));
    let entropy = shannon_entropy_bits(&values);
    let denom_categories = universe.unwrap_or(values.len());
    // Bogus categories beyond the known universe must not push
    // normalised entropy or coverage above 1.
    let normalized = if denom_categories > 1 {
        (entropy / (denom_categories as f64).log2()).min(1.0)
    } else {
        0.0
    };
    let (top, max_share) = match counts.iter().max_by_key(|(_, c)| *c) {
        Some((name, c)) if total > 0 => (Some(name.clone()), *c as f64 / total as f64),
        _ => (None, f64::NAN),
    };
    // Zero observations: derived statistics are undefined
    // (NaN + no_data), never the old numeric defaults that
    // read as a measured distribution. Coverage below stays
    // factual (0 observed of a known universe).
    let no_data = total == 0;
    let stat = |value: f64| if no_data { f64::NAN } else { value };
    Distribution {
        // A zero-size universe has no coverage denominator:
        // `None`, never a numeric 0.
        coverage: universe.and_then(|u| {
            if u == 0 {
                None
            } else {
                Some((values.len() as f64 / u as f64).min(1.0))
            }
        }),
        universe_size: universe,
        counts,
        total,
        no_data,
        entropy_bits: stat(entropy),
        normalized_entropy: stat(normalized),
        effective_categories: stat(entropy.exp2()),
        hhi: stat(herfindahl(&values)),
        max_share,
        top,
    }
}

/// Propagation family of a task, recovered from its id
/// (`PROP<seed>-<family>-<WxH>[-multi]`); `None` for tasks from
/// other generators, where shape is the honest label.
pub fn family_of(task: &Task) -> Option<&'static str> {
    PROPAGATION_FAMILIES
        .iter()
        .find(|fam| task.task_id.contains(&format!("-{fam}-")))
        .copied()
}

/// Exact task identity excluding provenance (id/seed/text):
/// two seeds producing this fingerprint produced the same task.
pub fn exact_fingerprint(task: &Task) -> String {
    let mut rules: Vec<String> = task
        .rules
        .iter()
        .map(|r| {
            let params: Vec<String> = r.params.iter().map(|(k, v)| format!("{k}={v}")).collect();
            format!("{}({})", r.kind, params.join(","))
        })
        .collect();
    rules.sort();
    format!(
        "{}x{}|{}|{}|sym={}|col={}|rules={}|ideal={}",
        task.width,
        task.height,
        task.shape_kind,
        task.symbol_mode,
        task.allowed_symbols.join(","),
        task.allowed_colors.join(","),
        rules.join(";"),
        task.ideal.rows_as_text().join("/")
    )
}

/// Structural identity: same shape/size/rule-kind multiset/
/// content breadth/filled count, regardless of exact cells.
pub fn structural_fingerprint(task: &Task) -> String {
    let mut kinds: Vec<&str> = task.rules.iter().map(|r| r.kind.as_str()).collect();
    kinds.sort_unstable();
    format!(
        "{}|{}x{}|kinds={}|colors_used={}|symbols_used={}|filled={}",
        task.shape_kind,
        task.width,
        task.height,
        kinds.join(","),
        task.ideal.colors_used().len(),
        task.ideal.symbols_used().len(),
        task.ideal.n_filled()
    )
}

/// Parameter combination key used for coverage and held-out
/// partitioning: family (or shape), size, rule-kind set,
/// palette sizes, mode.
pub fn parameter_combo(task: &Task) -> String {
    let kinds: BTreeSet<&str> = task.rules.iter().map(|r| r.kind.as_str()).collect();
    format!(
        "{}|{}x{}|kinds={}|pal={}c/{}s|{}",
        family_of(task).unwrap_or(&task.shape_kind),
        task.width,
        task.height,
        kinds.into_iter().collect::<Vec<_>>().join(","),
        task.allowed_colors.len(),
        task.allowed_symbols.len(),
        task.symbol_mode
    )
}

/// Structural similarity of two tasks, each component in
/// `[0, 1]`; `combined` is their mean. Self-similarity is 1.
/// Two tasks both empty in a component (no filled cells, or
/// no rules) score 1 in that component by the empty-set
/// Jaccard convention: they are identical in what was
/// compared, which is a measured identity of the compared
/// sets, not evidence about uncompared content.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Similarity {
    /// Jaccard of filled-cell positions.
    pub occupancy_jaccard: f64,
    /// Exact colour+symbol agreement over the union of filled
    /// positions (a position filled in only one task disagrees).
    pub content_agreement: f64,
    /// Multiset Jaccard of rule kinds (counts matter: dropping
    /// one of several same-kind rules still registers).
    pub rule_kind_jaccard: f64,
    /// Mean of the three components.
    pub combined: f64,
}

fn jaccard<T: Ord>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> f64 {
    let union = a.union(b).count();
    if union == 0 {
        return 1.0;
    }
    a.intersection(b).count() as f64 / union as f64
}

/// Similarity between two tasks (see [`Similarity`]).
pub fn similarity(a: &Task, b: &Task) -> Similarity {
    let occ_a: BTreeSet<(usize, usize)> =
        a.ideal.filled_cells().iter().map(|c| (c.x, c.y)).collect();
    let occ_b: BTreeSet<(usize, usize)> =
        b.ideal.filled_cells().iter().map(|c| (c.x, c.y)).collect();
    let cells_a: BTreeMap<(usize, usize), (&str, &str)> = a
        .ideal
        .filled_cells()
        .iter()
        .map(|c| ((c.x, c.y), (c.color.as_str(), c.symbol.as_str())))
        .collect();
    let cells_b: BTreeMap<(usize, usize), (&str, &str)> = b
        .ideal
        .filled_cells()
        .iter()
        .map(|c| ((c.x, c.y), (c.color.as_str(), c.symbol.as_str())))
        .collect();
    let union_positions: BTreeSet<&(usize, usize)> = cells_a.keys().chain(cells_b.keys()).collect();
    let content = if union_positions.is_empty() {
        1.0
    } else {
        let agree = union_positions
            .iter()
            .filter(|pos| cells_a.get(pos) == cells_b.get(pos) && cells_a.contains_key(pos))
            .count();
        agree as f64 / union_positions.len() as f64
    };
    let mut kinds_a: BTreeMap<&str, usize> = BTreeMap::new();
    for rule in &a.rules {
        *kinds_a.entry(rule.kind.as_str()).or_default() += 1;
    }
    let mut kinds_b: BTreeMap<&str, usize> = BTreeMap::new();
    for rule in &b.rules {
        *kinds_b.entry(rule.kind.as_str()).or_default() += 1;
    }
    let kind_keys: BTreeSet<&str> = kinds_a.keys().chain(kinds_b.keys()).copied().collect();
    let (mut kind_min, mut kind_max) = (0usize, 0usize);
    for kind in kind_keys {
        let (x, y) = (
            kinds_a.get(kind).copied().unwrap_or(0),
            kinds_b.get(kind).copied().unwrap_or(0),
        );
        kind_min += x.min(y);
        kind_max += x.max(y);
    }
    let occupancy = jaccard(&occ_a, &occ_b);
    let rule_kind = if kind_max == 0 {
        1.0
    } else {
        kind_min as f64 / kind_max as f64
    };
    Similarity {
        occupancy_jaccard: occupancy,
        content_agreement: content,
        rule_kind_jaccard: rule_kind,
        combined: (occupancy + content + rule_kind) / 3.0,
    }
}

/// Full diversity measurement of one batch.
///
/// Empty-evidence rule (2026-12-20): an empty batch is
/// `no_data`, and every rate/mean below is `NaN`, never a
/// numeric default -- duplicate_rate 0 read as "no
/// duplicates", mean similarity 0 as "maximally dissimilar",
/// and proven_unique_rate 0 as a measured failure, none of
/// which zero tasks establish. Likewise the pairwise
/// similarity statistics are `NaN` whenever
/// `pairs_compared == 0` (empty or singleton batch): no pairs
/// is not evidence of dissimilarity. The fields stay `f64`
/// because existing callers read, compare and do arithmetic
/// on them directly (an `Option<f64>` change breaks those
/// callers at compile time); `no_data`, the `NaN`s and the
/// summary wording carry the explicit absence, and the
/// `*_opt` accessors give new callers the `Option` surface
/// matching the codebase's null pattern.
#[derive(Clone, Debug)]
pub struct DiversityReport {
    /// Tasks measured.
    pub n_tasks: usize,
    /// True iff `n_tasks == 0`: nothing was measured and
    /// every rate/mean below is `NaN` (undefined), not zero.
    pub no_data: bool,
    /// Distinct exact fingerprints.
    pub n_unique_exact: usize,
    /// Tasks that duplicate an earlier exact fingerprint.
    pub duplicate_tasks: usize,
    /// `duplicate_tasks / n_tasks` (`NaN` iff `no_data`).
    pub duplicate_rate: f64,
    /// Distinct structural fingerprints.
    pub n_unique_structural: usize,
    /// Distinct parameter combinations.
    pub n_unique_combos: usize,
    /// Family distribution (universe: 6 propagation families;
    /// non-propagation tasks count under their shape).
    pub family: Distribution,
    /// Shape distribution (universe: [`SHAPE_KINDS`]).
    pub shape: Distribution,
    /// Grid-size distribution (`WxH`).
    pub size: Distribution,
    /// Rule-kind distribution over rule occurrences
    /// (universe: [`RULE_KINDS`]).
    pub rule_kind_occurrence: Distribution,
    /// Rule-kind distribution over per-task presence
    /// (universe: [`RULE_KINDS`]).
    pub rule_kind_presence: Distribution,
    /// Colour distribution over filled cells (universe:
    /// [`COLORS`]).
    pub color_cells: Distribution,
    /// Symbol distribution over filled cells (universe:
    /// [`SYMBOLS`]).
    pub symbol_cells: Distribution,
    /// Parameter-combination distribution (no fixed universe).
    pub combo: Distribution,
    /// Mean pairwise combined similarity (`NaN` when
    /// `pairs_compared == 0`).
    pub mean_pairwise_similarity: f64,
    /// Maximum pairwise combined similarity (`NaN` when
    /// `pairs_compared == 0`).
    pub max_pairwise_similarity: f64,
    /// Fraction of compared pairs with similarity above 0.8
    /// (`NaN` when `pairs_compared == 0`).
    pub frac_pairs_over_0_8: f64,
    /// Fraction of compared pairs with similarity above 0.9
    /// (`NaN` when `pairs_compared == 0`).
    pub frac_pairs_over_0_9: f64,
    /// Pairs actually compared (see [`MAX_EXACT_PAIRS`]).
    pub pairs_compared: usize,
    /// Mean filled fraction over tasks with a non-zero grid
    /// (`NaN` iff `no_data` or every task has zero cells: a
    /// zero-cell grid has no filled-fraction denominator, so
    /// it neither contributes 0 nor dilutes the mean).
    pub mean_filled_fraction: f64,
    /// Share of tasks claiming uniqueness under a recognised
    /// certificate method (flag + method; the re-proof itself
    /// is [`passes_privilege_gate`]'s job, not this report's).
    /// `NaN` iff `no_data`.
    pub proven_unique_rate: f64,
    /// Mean position-rule fraction (`NaN` iff `no_data`).
    pub mean_position_rule_fraction: f64,
}

impl DiversityReport {
    /// `duplicate_rate` as `Option`: `None` iff `no_data`.
    pub fn duplicate_rate_opt(&self) -> Option<f64> {
        if self.no_data || !self.duplicate_rate.is_finite() {
            None
        } else {
            Some(self.duplicate_rate)
        }
    }

    /// `proven_unique_rate` as `Option`: `None` iff `no_data`.
    pub fn proven_unique_rate_opt(&self) -> Option<f64> {
        if self.no_data || !self.proven_unique_rate.is_finite() {
            None
        } else {
            Some(self.proven_unique_rate)
        }
    }

    /// `mean_pairwise_similarity` as `Option`: `None` when no
    /// pair was compared.
    pub fn mean_pairwise_similarity_opt(&self) -> Option<f64> {
        if self.pairs_compared == 0 || !self.mean_pairwise_similarity.is_finite() {
            None
        } else {
            Some(self.mean_pairwise_similarity)
        }
    }

    /// `max_pairwise_similarity` as `Option`: `None` when no
    /// pair was compared.
    pub fn max_pairwise_similarity_opt(&self) -> Option<f64> {
        if self.pairs_compared == 0 || !self.max_pairwise_similarity.is_finite() {
            None
        } else {
            Some(self.max_pairwise_similarity)
        }
    }
    /// `frac_pairs_over_0_8` as `Option`: `None` when no pair
    /// was compared.
    pub fn frac_pairs_over_0_8_opt(&self) -> Option<f64> {
        if self.pairs_compared == 0 || !self.frac_pairs_over_0_8.is_finite() {
            None
        } else {
            Some(self.frac_pairs_over_0_8)
        }
    }
    /// `frac_pairs_over_0_9` as `Option`: `None` when no pair
    /// was compared.
    pub fn frac_pairs_over_0_9_opt(&self) -> Option<f64> {
        if self.pairs_compared == 0 || !self.frac_pairs_over_0_9.is_finite() {
            None
        } else {
            Some(self.frac_pairs_over_0_9)
        }
    }
    /// `mean_filled_fraction` as `Option`: `None` iff it is
    /// `NaN` (empty batch, or no task with a non-zero grid).
    pub fn mean_filled_fraction_opt(&self) -> Option<f64> {
        if !self.mean_filled_fraction.is_finite() {
            None
        } else {
            Some(self.mean_filled_fraction)
        }
    }
    /// `mean_position_rule_fraction` as `Option`: `None` iff
    /// `no_data`.
    pub fn mean_position_rule_fraction_opt(&self) -> Option<f64> {
        if self.no_data || !self.mean_position_rule_fraction.is_finite() {
            None
        } else {
            Some(self.mean_position_rule_fraction)
        }
    }

    /// Multi-line human summary, one dimension per line. An
    /// empty batch summarises as explicit `no_data` (never
    /// zeroed rates), and a batch with no compared pair says
    /// so on the similarity line instead of printing zeros.
    pub fn summary(&self) -> String {
        if self.no_data {
            return "n=0 no_data: no tasks measured; duplicate/proven-unique rates, \
                    similarity and means are undefined (not zero)"
                .to_string();
        }
        let similarity_line = if self.pairs_compared == 0 {
            "similarity: no_data (pairs=0; no pair compared, dissimilarity not measured)"
                .to_string()
        } else {
            format!(
                "similarity: mean={} max={} frac>0.8={} frac>0.9={} pairs={}",
                summary_f64(self.mean_pairwise_similarity, 4),
                summary_f64(self.max_pairwise_similarity, 4),
                summary_f64(self.frac_pairs_over_0_8, 4),
                summary_f64(self.frac_pairs_over_0_9, 4),
                self.pairs_compared,
            )
        };
        format!(
            "n={} unique_exact={} dup_rate={} unique_structural={} unique_combos={}\n\
             family: {}\nshape: {}\nsize: {}\nrule_kind(occ): {}\n\
             rule_kind(presence): {}\ncolor_cells: {}\nsymbol_cells: {}\ncombo: {}\n\
             {}\n\
             mean_filled_fraction={} proven_unique_rate={} mean_position_frac={}",
            self.n_tasks,
            self.n_unique_exact,
            summary_f64(self.duplicate_rate, 4),
            self.n_unique_structural,
            self.n_unique_combos,
            self.family.summary(),
            self.shape.summary(),
            self.size.summary(),
            self.rule_kind_occurrence.summary(),
            self.rule_kind_presence.summary(),
            self.color_cells.summary(),
            self.symbol_cells.summary(),
            self.combo.summary(),
            similarity_line,
            match self.mean_filled_fraction_opt() {
                Some(v) => format!("{v:.4}"),
                None => "no_data".to_string(),
            },
            summary_f64(self.proven_unique_rate, 4),
            summary_f64(self.mean_position_rule_fraction, 4),
        )
    }
}

/// Measure the diversity of a batch. Pure and deterministic;
/// an empty batch yields a `no_data` report (rates/means
/// `NaN`, never zeroed findings), never a panic.
pub fn diversity_report(tasks: &[Task]) -> DiversityReport {
    let mut exact: BTreeSet<String> = BTreeSet::new();
    let mut structural: BTreeSet<String> = BTreeSet::new();
    let mut family: BTreeMap<String, usize> = BTreeMap::new();
    let mut shape: BTreeMap<String, usize> = BTreeMap::new();
    let mut size: BTreeMap<String, usize> = BTreeMap::new();
    let mut kind_occ: BTreeMap<String, usize> = BTreeMap::new();
    let mut kind_pres: BTreeMap<String, usize> = BTreeMap::new();
    let mut colors: BTreeMap<String, usize> = BTreeMap::new();
    let mut symbols: BTreeMap<String, usize> = BTreeMap::new();
    let mut combos: BTreeMap<String, usize> = BTreeMap::new();
    let mut filled_fraction_sum = 0.0;
    let mut filled_fraction_tasks = 0usize;
    let mut all_propagation = true;
    let mut proven = 0usize;
    let mut position_sum = 0.0;
    for task in tasks {
        exact.insert(exact_fingerprint(task));
        structural.insert(structural_fingerprint(task));
        if family_of(task).is_none() {
            all_propagation = false;
        }
        *family
            .entry(family_of(task).unwrap_or(&task.shape_kind).to_string())
            .or_default() += 1;
        *shape.entry(task.shape_kind.clone()).or_default() += 1;
        *size
            .entry(format!("{}x{}", task.width, task.height))
            .or_default() += 1;
        let mut present: BTreeSet<&str> = BTreeSet::new();
        for rule in &task.rules {
            *kind_occ.entry(rule.kind.clone()).or_default() += 1;
            present.insert(rule.kind.as_str());
        }
        for kind in present {
            *kind_pres.entry(kind.to_string()).or_default() += 1;
        }
        for cell in task.ideal.filled_cells() {
            *colors.entry(cell.color.clone()).or_default() += 1;
            *symbols.entry(cell.symbol.clone()).or_default() += 1;
        }
        *combos.entry(parameter_combo(task)).or_default() += 1;
        let cells = task.width.saturating_mul(task.height);
        if cells > 0 {
            filled_fraction_sum += (task.ideal.n_filled() as f64 / cells as f64).min(1.0);
            filled_fraction_tasks += 1;
        }
        // A bare unique flag is a claim, not proof: only a
        // recognised certificate method counts toward the rate.
        if engine_uniqueness::uniqueness::is_confirmed_fields(task.unique, &task.uniqueness_method)
        {
            proven += 1;
        }
        // Non-finite position fraction is corrupt: count it at
        // the worst end (fully pinned), never as NaN or as 0.
        position_sum += if task.position_rule_fraction.is_finite() {
            task.position_rule_fraction.clamp(0.0, 1.0)
        } else {
            1.0
        };
    }
    let n = tasks.len();
    // Pairwise similarity, exact up to MAX_EXACT_PAIRS pairs,
    // then a deterministic stride sample over the pair index.
    let total_pairs = if n < 2 {
        0
    } else {
        n.saturating_mul(n - 1) / 2
    };
    let stride = if total_pairs > MAX_EXACT_PAIRS {
        total_pairs.div_ceil(MAX_EXACT_PAIRS)
    } else {
        1
    };
    let (mut pair_index, mut compared) = (0usize, 0usize);
    let (mut sim_sum, mut sim_max, mut over_0_8, mut over_0_9) = (0.0, 0.0, 0usize, 0usize);
    for i in 0..n {
        for j in (i + 1)..n {
            if pair_index % stride == 0 {
                let sim = similarity(&tasks[i], &tasks[j]).combined;
                sim_sum += sim;
                if sim > sim_max {
                    sim_max = sim;
                }
                if sim > 0.8 {
                    over_0_8 += 1;
                }
                if sim > 0.9 {
                    over_0_9 += 1;
                }
                compared += 1;
            }
            pair_index += 1;
        }
    }
    // No compared pair (empty/singleton batch): similarity
    // statistics are undefined (NaN), never 0-as-dissimilar.
    let frac = |count: usize| {
        if compared == 0 {
            f64::NAN
        } else {
            count as f64 / compared as f64
        }
    };
    DiversityReport {
        n_tasks: n,
        no_data: n == 0,
        n_unique_exact: exact.len(),
        duplicate_tasks: n - exact.len(),
        duplicate_rate: if n == 0 {
            f64::NAN
        } else {
            (n - exact.len()) as f64 / n as f64
        },
        n_unique_structural: structural.len(),
        n_unique_combos: combos.len(),
        family: distribution(
            family,
            if all_propagation && n > 0 {
                Some(PROPAGATION_FAMILIES.len())
            } else {
                None
            },
        ),
        shape: distribution(shape, Some(SHAPE_KINDS.len())),
        size: distribution(size, None),
        rule_kind_occurrence: distribution(kind_occ, Some(RULE_KINDS.len())),
        rule_kind_presence: distribution(kind_pres, Some(RULE_KINDS.len())),
        color_cells: distribution(colors, Some(COLORS.len())),
        symbol_cells: distribution(symbols, Some(SYMBOLS.len())),
        combo: distribution(combos, None),
        mean_pairwise_similarity: if compared == 0 {
            f64::NAN
        } else {
            sim_sum / compared as f64
        },
        max_pairwise_similarity: if compared == 0 { f64::NAN } else { sim_max },
        frac_pairs_over_0_8: frac(over_0_8),
        frac_pairs_over_0_9: frac(over_0_9),
        pairs_compared: compared,
        mean_filled_fraction: if filled_fraction_tasks == 0 {
            f64::NAN
        } else {
            filled_fraction_sum / filled_fraction_tasks as f64
        },
        proven_unique_rate: if n == 0 {
            f64::NAN
        } else {
            proven as f64 / n as f64
        },
        mean_position_rule_fraction: if n == 0 {
            f64::NAN
        } else {
            position_sum / n as f64
        },
    }
}

/// Rule kinds in the universe that no task in the batch uses:
/// the explicit coverage gap, named rather than hidden inside
/// a coverage fraction.
pub fn uncovered_rule_kinds(tasks: &[Task]) -> Vec<&'static str> {
    let used: BTreeSet<&str> = tasks
        .iter()
        .flat_map(|t| t.rules.iter().map(|r| r.kind.as_str()))
        .collect();
    RULE_KINDS
        .iter()
        .filter(|k| !used.contains(*k))
        .copied()
        .collect()
}

/// Propagation families no task in the batch belongs to.
pub fn uncovered_families(tasks: &[Task]) -> Vec<&'static str> {
    let used: BTreeSet<&str> = tasks.iter().filter_map(family_of).collect();
    PROPAGATION_FAMILIES
        .iter()
        .filter(|f| !used.contains(*f))
        .copied()
        .collect()
}

/// Generation accounting: every attempt lands in exactly one
/// bucket, so `attempted == issued + rejected + errors` is an
/// invariant, not an estimate.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GenerationStats {
    /// Total generator calls.
    pub attempted: usize,
    /// Tasks accepted into the batch.
    pub issued: usize,
    /// Generator returned no proven task (`Ok(None)`).
    pub rejected_unproven: usize,
    /// Proven but an exact duplicate of an accepted task.
    pub rejected_duplicate: usize,
    /// Proven but above the similarity ceiling vs an accepted
    /// task.
    pub rejected_near_duplicate: usize,
    /// Proven but in a reserved held-out combination.
    pub rejected_held_out: usize,
    /// Failed the privilege re-check (unique/method/position
    /// fraction/filled floor/completeness).
    pub rejected_privilege: usize,
    /// Proven and privileged but solved exactly by a cheap
    /// shortcut baseline (mandatory gate since 2026-12-21;
    /// `reject_cheap_solved: false` no longer disables it).
    pub rejected_shortcut: usize,
    /// Generator returned an error.
    pub errors: usize,
}

impl GenerationStats {
    /// All rejected attempts (excluding errors).
    pub fn rejected(&self) -> usize {
        [
            self.rejected_unproven,
            self.rejected_duplicate,
            self.rejected_near_duplicate,
            self.rejected_held_out,
            self.rejected_privilege,
            self.rejected_shortcut,
        ]
        .iter()
        .fold(0usize, |a, &c| a.saturating_add(c))
    }

    /// True iff the accounting invariant holds exactly.
    pub fn accounting_ok(&self) -> bool {
        // u128: hand-built corrupt counters cannot wrap into a pass.
        self.attempted as u128
            == self.issued as u128
                + self.rejected_unproven as u128
                + self.rejected_duplicate as u128
                + self.rejected_near_duplicate as u128
                + self.rejected_held_out as u128
                + self.rejected_privilege as u128
                + self.rejected_shortcut as u128
                + self.errors as u128
    }

    /// Issued over attempted (`NaN` when nothing attempted:
    /// zero attempts establish neither a 0 yield nor a 0
    /// rejection rate; `attempted` itself stays visible).
    pub fn yield_rate(&self) -> f64 {
        if self.attempted == 0 {
            f64::NAN
        } else {
            (self.issued as f64 / self.attempted as f64).min(1.0)
        }
    }

    /// True iff nothing was attempted: yield/rejection rates
    /// are then `NaN` (undefined), not zero.
    pub fn no_data(&self) -> bool {
        self.attempted == 0
    }

    /// `yield_rate` as `Option`: `None` iff `no_data()`.
    pub fn yield_rate_opt(&self) -> Option<f64> {
        if self.no_data() {
            None
        } else {
            Some(self.yield_rate())
        }
    }

    /// `rejection_rate` as `Option`: `None` iff `no_data()`.
    pub fn rejection_rate_opt(&self) -> Option<f64> {
        if self.no_data() {
            None
        } else {
            Some(self.rejection_rate())
        }
    }

    /// Rejected over attempted (`NaN` when nothing attempted).
    pub fn rejection_rate(&self) -> f64 {
        if self.attempted == 0 {
            f64::NAN
        } else {
            (self.rejected() as f64 / self.attempted as f64).min(1.0)
        }
    }
}

/// Deterministic FNV-1a hash, for held-out partitioning and
/// seed derivation. Reporting/partitioning only, never a
/// security boundary.
pub fn fnv1a(text: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.bytes() {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// True iff `combo` falls in the reserved held-out partition
/// (`hash(combo) % modulus == residue`). A modulus of 0 or 1
/// reserves nothing/everything degenerate input is treated as
/// "no reservation" for 0 and full reservation for 1 with
/// residue 0, exactly as the arithmetic says.
pub fn is_held_out_combo(combo: &str, modulus: u64, residue: u64) -> bool {
    modulus > 0 && fnv1a(combo) % modulus == residue % modulus
}

/// Split tasks into (issued, held-out) by parameter
/// combination. The two sides are combination-disjoint by
/// construction: a combination hashes to exactly one side.
pub fn partition_held_out(tasks: &[Task], modulus: u64, residue: u64) -> (Vec<Task>, Vec<Task>) {
    let mut issued = Vec::new();
    let mut held_out = Vec::new();
    for task in tasks {
        if is_held_out_combo(&parameter_combo(task), modulus, residue) {
            held_out.push(task.clone());
        } else {
            issued.push(task.clone());
        }
    }
    (issued, held_out)
}

/// Held-out combination leakage between two task sets.
///
/// Empty-evidence rule (2026-12-20): with zero held-out
/// combinations the leakage denominator is zero, so
/// `no_data` is true and `leakage_rate` is `NaN` -- never
/// 0.0, which read as measured "no leakage" on no evidence
/// (a hash partition can legitimately reserve nothing).
/// With held-out combinations present but none issued,
/// `leakage_rate` 0.0 is factual (0 of the held-out
/// combinations appear in an empty issued set) and the
/// counts/summary show `issued_combos=0` so it is not
/// mistaken for evidence about a generator.
#[derive(Clone, Debug, PartialEq)]
pub struct HeldOutComboReport {
    /// Distinct combinations in the issued set.
    pub issued_combos: usize,
    /// Distinct combinations in the held-out set.
    pub held_out_combos: usize,
    /// True iff `held_out_combos == 0`: `leakage_rate` is
    /// `NaN` (undefined), not zero.
    pub no_data: bool,
    /// Combinations present on both sides, sorted.
    pub overlapping_combos: Vec<String>,
    /// Overlapping over held-out combinations (`NaN` iff
    /// `no_data`).
    pub leakage_rate: f64,
}

impl HeldOutComboReport {
    /// True iff no held-out combination leaked into issued.
    /// This is an overlap check, not an evidence claim: an
    /// empty side (see `issued_combos`/`held_out_combos`)
    /// trivially has no overlap, and callers needing evidence
    /// must check those counts -- a hash partition legitimately
    /// reserves nothing at some moduli.
    pub fn disjoint(&self) -> bool {
        self.overlapping_combos.is_empty()
    }

    /// `leakage_rate` as `Option`: `None` iff `no_data`.
    pub fn leakage_rate_opt(&self) -> Option<f64> {
        if self.no_data || !self.leakage_rate.is_finite() {
            None
        } else {
            Some(self.leakage_rate)
        }
    }

    /// One-line summary; an empty held-out side summarises as
    /// explicit `no_data`, never `leakage=0`.
    pub fn summary(&self) -> String {
        match self.leakage_rate_opt() {
            Some(rate) => format!(
                "issued_combos={} held_out_combos={} overlap={} leakage={rate:.4}",
                self.issued_combos,
                self.held_out_combos,
                self.overlapping_combos.len()
            ),
            None => format!(
                "issued_combos={} held_out_combos={} overlap={} leakage=no_data \
                 (no held-out combinations; leakage not measured)",
                self.issued_combos,
                self.held_out_combos,
                self.overlapping_combos.len()
            ),
        }
    }
}

/// Measure combination leakage from held-out into issued.
pub fn held_out_combo_report(issued: &[Task], held_out: &[Task]) -> HeldOutComboReport {
    let issued_set: BTreeSet<String> = issued.iter().map(parameter_combo).collect();
    let held_set: BTreeSet<String> = held_out.iter().map(parameter_combo).collect();
    let overlapping: Vec<String> = issued_set.intersection(&held_set).cloned().collect();
    HeldOutComboReport {
        leakage_rate: if held_set.is_empty() {
            f64::NAN
        } else {
            overlapping.len() as f64 / held_set.len() as f64
        },
        no_data: held_set.is_empty(),
        issued_combos: issued_set.len(),
        held_out_combos: held_set.len(),
        overlapping_combos: overlapping,
    }
}

/// Options for [`generate_diverse_batch`].
#[derive(Clone, Debug)]
pub struct DiverseBatchOptions {
    /// Base seed; the whole batch is deterministic in it.
    pub seed: u64,
    /// Tasks requested.
    pub count: usize,
    /// Families to stratify over (subset of
    /// [`PROPAGATION_FAMILIES`]).
    pub families: Vec<String>,
    /// Square grid sizes to stratify over (ignored when
    /// `size_pairs` is non-empty).
    pub sizes: Vec<usize>,
    /// Rectangular `(width, height)` grid sizes to stratify
    /// over, for aspect-ratio diversity beyond squares. Empty
    /// means use the square `sizes`.
    pub size_pairs: Vec<(usize, usize)>,
    /// Contents to stratify over (`single`/`multi`); illegal
    /// family/content pairs are excluded from the strata, not
    /// attempted (irregular is single-only, the combined
    /// families are multi-only, by generator design).
    pub contents: Vec<String>,
    /// Attempts per slot before that stratum is recorded as
    /// failed for this round and the sampler moves on.
    pub max_attempts_per_slot: usize,
    /// Similarity ceiling: a candidate more similar than this
    /// to any accepted task is rejected as a near-duplicate.
    /// Must be in `(0, 1]`; 1.0 rejects only exact duplicates
    /// (similarity exactly 1 is still caught by fingerprint).
    pub max_similarity: f64,
    /// When set, combinations in this hash partition are
    /// reserved held-out and never issued.
    pub held_out_modulus: Option<u64>,
    /// Residue of the held-out partition.
    pub held_out_residue: u64,
    /// Rotate 4-colour/4-symbol palette windows over the full
    /// 8/8 universes per slot. Without rotation the generator
    /// default palette covers only 4 of 8 colours and symbols
    /// (measured); rotation reaches 8/8 without changing any
    /// rule or proof obligation.
    pub rotate_palettes: bool,
    /// Request `extra_rule_kinds` from the propagation
    /// generator: emit `percentage` / `mixed` /
    /// `adjacency_require` where non-vacuously derivable,
    /// substituted for redundant `count` rules. Default true
    /// (closes the measured 8/11 rule-kind cap of a stratified
    /// batch); false reproduces the pre-2026-12-19 batch.
    /// Coverage is batch-level: `mixed` cannot occur in single
    /// content and `adjacency_require` is conditional on the
    /// ideal's adjacency, so no per-task promise is made.
    pub extra_rule_kinds: bool,
    /// Anti-shortcut admission gate (`crate::shortcut_gate`)
    /// at generation: a candidate a cheap baseline solves
    /// exactly is rejected (counted in `rejected_shortcut`)
    /// and the stratum retries, so every issued task is
    /// admitted. MANDATORY since 2026-12-21: this field is
    /// retained for API compatibility but no longer disables
    /// the gate — `false` is ignored, because an opt-out on a
    /// headline issuance path is exactly how cheap-solved
    /// tasks leaked (tiling size-25 single-content: 15/40
    /// ungated tasks solved by position-copy baselines).
    /// Measured need (2026-12-19, seed 20261218, 120 tasks):
    /// 2 tiling tasks were solved exactly by copying position
    /// pins through the tiling periods.
    pub reject_cheap_solved: bool,
}

impl Default for DiverseBatchOptions {
    fn default() -> Self {
        DiverseBatchOptions {
            seed: 0,
            count: 60,
            families: PROPAGATION_FAMILIES.iter().map(|s| s.to_string()).collect(),
            // 5x5 is excluded by default: measured yield there
            // is 0/20 for irregular, symmetry_irregular and
            // pyramid-multi, so it would burn the attempt
            // budget; callers may still request it explicitly
            // and will see the failures in the stats.
            sizes: vec![9, 13, 17, 21, 25],
            size_pairs: Vec::new(),
            contents: vec!["single".to_string(), "multi".to_string()],
            max_attempts_per_slot: 24,
            max_similarity: 0.90,
            held_out_modulus: None,
            held_out_residue: 0,
            rotate_palettes: true,
            extra_rule_kinds: true,
            reject_cheap_solved: true,
        }
    }
}

/// A generated diverse batch with its full accounting.
#[derive(Clone, Debug)]
pub struct DiverseBatch {
    /// Accepted tasks, in acceptance order.
    pub tasks: Vec<Task>,
    /// Tasks requested.
    pub requested: usize,
    /// Attempt accounting (see [`GenerationStats`]).
    pub stats: GenerationStats,
    /// Strata (`family/content/size`) that exhausted their
    /// per-slot attempts at least once, sorted, deduplicated.
    pub failed_strata: Vec<String>,
    /// Diversity measurement of `tasks`.
    pub report: DiversityReport,
}

impl DiverseBatch {
    /// Requested minus issued; 0 means the quota was met
    /// without relaxing any privilege.
    pub fn shortfall(&self) -> usize {
        self.requested.saturating_sub(self.tasks.len())
    }
}

fn legal_contents(family: &str, requested: &[String]) -> Vec<String> {
    let allowed: &[&str] = match family {
        "irregular" => &["single"],
        "symmetry_tiling" | "symmetry_irregular" => &["multi"],
        _ => &["single", "multi"],
    };
    requested
        .iter()
        .filter(|c| allowed.contains(&c.as_str()))
        .cloned()
        .collect()
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The privilege gate, re-checked on every candidate however
/// it was produced: proven unique by propagation, position
/// rules below half the rule set, filled floor, complete task
/// (ideal satisfies every rule). Diversity never overrides it.
///
/// The stored fields are claims, never evidence (2026-12-20
/// adversarial audit): the position-rule fraction is recomputed
/// from the rules (a forged negative/zero field cannot pass),
/// and the uniqueness certificate is re-proven on the task
/// itself via `verify_task_certificate`.
pub fn passes_privilege_gate(task: &Task) -> bool {
    // Duplicate rules are redundant, not stronger evidence:
    // they are deduplicated before the fraction recomputation
    // and the certificate re-proof, so duplicates can neither
    // dilute the position fraction nor break the re-proof.
    // (Measured 2026-12-20: the propagation generator itself
    // can emit a duplicated position pin, e.g. seed 1907042637
    // tiling 2x7 multi; that prompt-level duplication is a
    // generator issue, recorded in the audit note.)
    let mut deduped = task.clone();
    deduped
        .rules
        .sort_by(|a, b| a.kind.cmp(&b.kind).then(a.params.cmp(&b.params)));
    deduped.rules.dedup();
    let recomputed_position_fraction = if deduped.rules.is_empty() {
        1.0
    } else {
        deduped
            .rules
            .iter()
            .filter(|r| r.kind == "position")
            .count() as f64
            / deduped.rules.len() as f64
    };
    task.unique
        && task.uniqueness_method == "propagation"
        && task.position_rule_fraction.is_finite()
        && (0.0..0.5).contains(&task.position_rule_fraction)
        && recomputed_position_fraction < 0.5
        && task.ideal.n_filled() >= MIN_FILLED_CELLS
        && validate_task_complete(task).is_ok()
        && engine_uniqueness::uniqueness::verify_task_certificate(&deduped).is_ok()
}

/// Generate a stratified, deduplicated, similarity-capped
/// batch. Strata are the legal (family, content, size)
/// combinations, visited round-robin across families in a
/// seed-determined order so even a prefix of the batch spans
/// every family; each slot retries with derived seeds until a
/// candidate passes the privilege gate, is not an exact or
/// near duplicate, and is not in a reserved held-out
/// combination. Exhausted strata and any shortfall are
/// reported, never silently filled with weaker tasks.
pub fn generate_diverse_batch(opts: &DiverseBatchOptions) -> Result<DiverseBatch, String> {
    if opts.count == 0 {
        return Err("diverse batch count must be positive".into());
    }
    if opts.families.is_empty() || opts.sizes.is_empty() || opts.contents.is_empty() {
        return Err("families, sizes and contents must all be non-empty".into());
    }
    for family in &opts.families {
        if !PROPAGATION_FAMILIES.contains(&family.as_str()) {
            return Err(format!("unknown propagation family {family:?}"));
        }
    }
    for content in &opts.contents {
        if content != "single" && content != "multi" {
            return Err(format!("unknown content {content:?}"));
        }
    }
    if opts.sizes.contains(&0) || opts.size_pairs.iter().any(|&(w, h)| w == 0 || h == 0) {
        return Err("sizes must be positive".into());
    }
    let size_pairs: Vec<(usize, usize)> = if opts.size_pairs.is_empty() {
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        opts.sizes
            .iter()
            .copied()
            .filter(|v| seen.insert(*v))
            .map(|s| (s, s))
            .collect()
    } else {
        opts.size_pairs.clone()
    };
    if opts.max_attempts_per_slot == 0 {
        return Err("max_attempts_per_slot must be positive".into());
    }
    if !(opts.max_similarity > 0.0 && opts.max_similarity <= 1.0) {
        return Err(format!(
            "max_similarity must be in (0, 1], got {}",
            opts.max_similarity
        ));
    }
    if opts.held_out_modulus == Some(0) {
        return Err("held_out_modulus must be positive when set".into());
    }
    // Duplicate strata entries would silently re-weight the
    // round-robin; deduplicate, preserving order.
    let dedup = |values: &[String]| -> Vec<String> {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        values
            .iter()
            .filter(|v| seen.insert(v.as_str()))
            .cloned()
            .collect()
    };
    let families = dedup(&opts.families);
    let contents = dedup(&opts.contents);
    let size_pairs: Vec<(usize, usize)> = {
        let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
        size_pairs
            .iter()
            .copied()
            .filter(|v| seen.insert(*v))
            .collect()
    };

    // Build strata, grouped by family, seed-shuffled within
    // each family, then interleaved across families.
    let mut by_family: Vec<Vec<(String, String, usize, usize)>> = Vec::new();
    for family in &families {
        let mut strata = Vec::new();
        for content in legal_contents(family, &contents) {
            for &(width, height) in &size_pairs {
                strata.push((family.clone(), content.clone(), width, height));
            }
        }
        // Deterministic Fisher-Yates from the base seed.
        let mut state = splitmix64(opts.seed ^ fnv1a(family));
        for i in (1..strata.len()).rev() {
            state = splitmix64(state);
            let j = (state % (i as u64 + 1)) as usize;
            strata.swap(i, j);
        }
        if !strata.is_empty() {
            by_family.push(strata);
        }
    }
    if by_family.is_empty() {
        return Err("no legal (family, content, size) strata".into());
    }
    let mut strata_order: Vec<(String, String, usize, usize)> = Vec::new();
    let mut round = 0usize;
    loop {
        let mut progressed = false;
        for family_strata in &by_family {
            if let Some(stratum) = family_strata.get(round) {
                strata_order.push(stratum.clone());
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
        round += 1;
    }

    let mut tasks: Vec<Task> = Vec::new();
    let mut fingerprints: BTreeSet<String> = BTreeSet::new();
    let mut stats = GenerationStats::default();
    let mut failed: BTreeSet<String> = BTreeSet::new();
    // Total attempt budget: bounded work, explicit shortfall.
    let max_total_attempts = opts
        .count
        .saturating_mul(opts.max_attempts_per_slot)
        .saturating_mul(4);
    let mut slot = 0usize;
    // Strata whose every candidate landed in a reserved
    // held-out combination: the combination is largely fixed
    // by the stratum, so retrying it only burns attempts
    // (measured: 1150 held-out rejections for 120 issued
    // before this learning step). Blocked strata are skipped
    // in later rounds; if every stratum blocks, the batch
    // ends with an explicit shortfall instead of looping.
    let mut blocked_strata: BTreeSet<usize> = BTreeSet::new();
    while tasks.len() < opts.count && stats.attempted < max_total_attempts {
        if blocked_strata.len() >= strata_order.len() {
            break;
        }
        let stratum_index = slot % strata_order.len();
        if blocked_strata.contains(&stratum_index) {
            slot += 1;
            continue;
        }
        let (family, content, width, height) = &strata_order[stratum_index];
        let held_out_before = stats.rejected_held_out;
        let mut accepted = false;
        for attempt in 0..opts.max_attempts_per_slot {
            if stats.attempted >= max_total_attempts {
                break;
            }
            let seed = splitmix64(
                opts.seed
                    ^ (slot as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    ^ (attempt as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9),
            ) & ((1u64 << 31) - 1);
            stats.attempted += 1;
            let (colors, symbols) = if opts.rotate_palettes {
                let window = |universe: &[&str], offset: usize| -> Vec<String> {
                    (0..4)
                        .map(|i| universe[(offset + i) % universe.len()].to_string())
                        .collect()
                };
                (
                    Some(window(&COLORS, slot % COLORS.len())),
                    Some(window(&SYMBOLS, (slot * 3 + 1) % SYMBOLS.len())),
                )
            } else {
                (None, None)
            };
            let candidate = generate_propagation_task(&PropagationOptions {
                seed: Some(seed),
                width: Some(*width),
                height: Some(*height),
                family: Some(family.clone()),
                content: Some(content.clone()),
                colors,
                symbols,
                extra_rule_kinds: opts.extra_rule_kinds,
                ..Default::default()
            });
            let task = match candidate {
                Ok(Some(task)) => task,
                Ok(None) => {
                    stats.rejected_unproven += 1;
                    continue;
                }
                Err(_) => {
                    stats.errors += 1;
                    continue;
                }
            };
            if !passes_privilege_gate(&task) {
                stats.rejected_privilege += 1;
                continue;
            }
            if !crate::shortcut_gate::gate_task(&task).admitted {
                stats.rejected_shortcut += 1;
                continue;
            }
            if let Some(modulus) = opts.held_out_modulus {
                if is_held_out_combo(&parameter_combo(&task), modulus, opts.held_out_residue) {
                    stats.rejected_held_out += 1;
                    // The combination is largely fixed by the
                    // stratum: three held-out rejections in one
                    // slot identify a reserved stratum; stop
                    // burning the slot's remaining attempts.
                    if stats.rejected_held_out - held_out_before >= 3 {
                        break;
                    }
                    continue;
                }
            }
            let fingerprint = exact_fingerprint(&task);
            if fingerprints.contains(&fingerprint) {
                stats.rejected_duplicate += 1;
                continue;
            }
            if tasks.iter().any(|accepted_task| {
                similarity(accepted_task, &task).combined > opts.max_similarity
            }) {
                stats.rejected_near_duplicate += 1;
                continue;
            }
            fingerprints.insert(fingerprint);
            tasks.push(task);
            stats.issued += 1;
            accepted = true;
            break;
        }
        if !accepted {
            failed.insert(format!("{family}/{content}/{width}x{height}"));
            if stats.rejected_held_out - held_out_before >= 3 {
                blocked_strata.insert(stratum_index);
            }
        }
        slot += 1;
    }

    let report = diversity_report(&tasks);
    Ok(DiverseBatch {
        tasks,
        requested: opts.count,
        stats,
        failed_strata: failed.into_iter().collect(),
        report,
    })
}

// ---------------------------------------------------------------------------
// Astronomical lower bounds, resource impossibility, and
// thinking-cost separation -- with explicit no-overclaim limits.
//
// What is proven here is arithmetic, nothing more:
// * The candidate-drawing space of a W x H grid over C colours
//   and S symbols has exactly (C*S + 1)^(W*H) elements (each
//   cell empty or one colour/symbol pair). Its log10 is exact.
// * Any procedure that ENUMERATES that space, or MEMORISES one
//   entry per element, needs that many steps/entries. Against
//   an explicit resource budget B (log10 given by the caller),
//   enumeration/memorisation is impossible when log10(space)
//   exceeds log10(B) -- by that many orders of magnitude.
// * Flexible variable rules multiply the description space:
//   rule-kind subsets alone number 2^11 = 2048, before any
//   parameter values; family x content x size strata multiply
//   further. The pattern a solver must infer is therefore not
//   a fixed template: the same family at a new size/content/
//   rule subset is a new combination (see held-out combos).
//
// What is NOT claimed (overclaim guard):
// * The candidate space is NOT the proven-unique task space.
//   How many of those drawings carry a uniqueness proof is
//   measured (yield/rejection above), never extrapolated from
//   the candidate count.
// * An enumeration lower bound is NOT a lower bound on model
//   thinking. A solver that infers the rule need not enumerate;
//   that is exactly the capability being measured. The bound
//   separates three costs that must not be conflated:
//   (1) engine cost: witness-first construction + propagation
//       proof, polynomial in grid size by construction;
//   (2) enumeration/memorisation cost: bounded below by the
//       space size, astronomically beyond physical budgets at
//       moderate sizes;
//   (3) model thinking cost: unknown, measured empirically
//       (tokens/time/accuracy), never derived from (2).
// * Reference budgets (atoms in the observable universe
//   ~10^80, etc.) are order-of-magnitude conventions supplied
//   as named constants so the comparison is explicit and
//   replaceable, not physical theorems proved here.
// ---------------------------------------------------------------------------

/// log10 of the conventional order-of-magnitude estimate of
/// atoms in the observable universe (~10^80). A reference
/// budget for enumeration/memorisation comparisons only.
pub const LOG10_ATOMS_OBSERVABLE_UNIVERSE: f64 = 80.0;
/// log10 of an intentionally generous compute budget: one
/// operation per atom per Planck time for the age of the
/// universe is ~10^(80+61+18) ~ 10^159; rounded up to 10^160
/// so the impossibility margin is understated, not inflated.
pub const LOG10_GENEROUS_UNIVERSE_OPS: f64 = 160.0;

/// Exact log10 sizes of the spaces around one grid/palette.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SpaceBounds {
    /// Grid width.
    pub width: usize,
    /// Grid height.
    pub height: usize,
    /// Colours in the palette.
    pub colors: usize,
    /// Symbols in the palette.
    pub symbols: usize,
    /// log10 of candidate drawings, `(C*S+1)^(W*H)`.
    pub log10_candidate_drawings: f64,
    /// log10 of filled/empty occupancy patterns, `2^(W*H)`.
    pub log10_occupancy_patterns: f64,
    /// log10 of rule-kind subsets, `2^|RULE_KINDS|`.
    pub log10_rule_kind_subsets: f64,
    /// Orders of magnitude by which candidate drawings exceed
    /// the atoms budget (negative = fits inside it).
    pub margin_over_atoms: f64,
    /// Orders of magnitude by which candidate drawings exceed
    /// the generous universe-operations budget.
    pub margin_over_universe_ops: f64,
}

impl SpaceBounds {
    /// True iff enumerating/memorising the candidate space
    /// exceeds the given log10 resource budget.
    pub fn enumeration_exceeds(&self, log10_budget: f64) -> bool {
        self.log10_candidate_drawings > log10_budget
    }

    /// One-line summary with the no-overclaim scope attached.
    pub fn summary(&self) -> String {
        format!(
            "{}x{} palette {}c/{}s: log10 candidates={} occupancy={} rule-kind subsets={}; \
             margin over atoms(10^80)={} orders, over generous universe ops(10^160)={} orders \
             [enumeration/memorisation bound only; not a thinking lower bound, \
             not a proven-unique task count]",
            self.width,
            self.height,
            self.colors,
            self.symbols,
            summary_f64(self.log10_candidate_drawings, 1),
            summary_f64(self.log10_occupancy_patterns, 1),
            summary_f64(self.log10_rule_kind_subsets, 2),
            summary_f64_signed(self.margin_over_atoms, 1),
            summary_f64_signed(self.margin_over_universe_ops, 1)
        )
    }
}

/// Exact space bounds for a grid and palette. Zero palette
/// entries are treated as one empty-only choice per cell
/// (space of exactly 1 drawing), never a panic or NaN.
pub fn space_bounds(width: usize, height: usize, colors: usize, symbols: usize) -> SpaceBounds {
    let cells = (width as f64) * (height as f64);
    let choices = (colors as f64) * (symbols as f64) + 1.0;
    let log10_candidates = cells * choices.log10();
    SpaceBounds {
        width,
        height,
        colors,
        symbols,
        log10_candidate_drawings: log10_candidates,
        log10_occupancy_patterns: cells * std::f64::consts::LOG10_2,
        log10_rule_kind_subsets: (RULE_KINDS.len() as f64) * std::f64::consts::LOG10_2,
        margin_over_atoms: log10_candidates - LOG10_ATOMS_OBSERVABLE_UNIVERSE,
        margin_over_universe_ops: log10_candidates - LOG10_GENEROUS_UNIVERSE_OPS,
    }
}

/// Number of legal (family, content, size) strata the diverse
/// sampler can expand over: flexible expansion multiplies
/// combinations while every issued task still needs its own
/// uniqueness proof (expansion never dilutes the privilege).
pub fn strata_count(families: &[String], contents: &[String], sizes: &[usize]) -> usize {
    families.iter().fold(0usize, |acc, family| {
        acc.saturating_add(
            legal_contents(family, contents)
                .len()
                .saturating_mul(sizes.len()),
        )
    })
}

/// Thinking-cost separation for one issued task: the three
/// costs that must be reported separately, never conflated.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ThinkingCostSeparation {
    /// Engine-side size: grid cells (construction + propagation
    /// proof scale with this, polynomially by construction).
    pub engine_cells: usize,
    /// Engine-side rule count.
    pub engine_rules: usize,
    /// log10 candidate drawings an enumerator/memoriser faces.
    pub log10_enumeration_space: f64,
    /// Position-rule fraction: how much of the solution is
    /// pinned per-cell rather than inferred from global rules
    /// (lower = more must be inferred, less can be copied).
    pub position_rule_fraction: f64,
}

impl ThinkingCostSeparation {
    /// One-line summary; model thinking cost is deliberately
    /// absent -- it is measured, not derived.
    pub fn summary(&self) -> String {
        format!(
            "engine: {} cells, {} rules (construction+proof); enumeration/memorisation space: \
             10^{} candidates; position-pinned fraction={}; model thinking cost: \
             measured empirically, not bounded by the enumeration space",
            self.engine_cells,
            self.engine_rules,
            summary_f64(self.log10_enumeration_space, 1),
            summary_f64(self.position_rule_fraction, 3)
        )
    }
}

/// Cost separation for a task (see [`ThinkingCostSeparation`]).
pub fn thinking_cost_separation(task: &Task) -> ThinkingCostSeparation {
    ThinkingCostSeparation {
        engine_cells: task.width.saturating_mul(task.height),
        engine_rules: task.rules.len(),
        log10_enumeration_space: space_bounds(
            task.width,
            task.height,
            task.allowed_colors.len(),
            task.allowed_symbols.len(),
        )
        .log10_candidate_drawings,
        position_rule_fraction: task.position_rule_fraction,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entropy_and_concentration_bounds() {
        assert_eq!(shannon_entropy_bits(&[]), 0.0);
        assert_eq!(shannon_entropy_bits(&[10]), 0.0);
        assert!((shannon_entropy_bits(&[5, 5]) - 1.0).abs() < 1e-12);
        assert!((shannon_entropy_bits(&[1, 1, 1, 1]) - 2.0).abs() < 1e-12);
        assert_eq!(herfindahl(&[10]), 1.0);
        assert!((herfindahl(&[5, 5]) - 0.5).abs() < 1e-12);
        assert_eq!(herfindahl(&[]), 0.0);
    }

    #[test]
    fn empty_batch_report_is_no_data_never_zeroed_findings() {
        // Regression (2026-12-20 audit): an empty batch used to
        // report duplicate_rate 0 / proven_unique_rate 0 /
        // mean similarity 0 -- no evidence reading as measured
        // findings. Now: explicit no_data, every rate/mean NaN.
        let report = diversity_report(&[]);
        assert!(report.no_data);
        assert_eq!(report.n_tasks, 0);
        assert_eq!(report.n_unique_exact, 0);
        assert_eq!(report.duplicate_tasks, 0);
        assert_eq!(report.pairs_compared, 0);
        for value in [
            report.duplicate_rate,
            report.proven_unique_rate,
            report.mean_pairwise_similarity,
            report.max_pairwise_similarity,
            report.frac_pairs_over_0_8,
            report.frac_pairs_over_0_9,
            report.mean_filled_fraction,
            report.mean_position_rule_fraction,
        ] {
            assert!(
                value.is_nan(),
                "empty-evidence rate must be NaN, got {value}"
            );
        }
        assert_eq!(report.duplicate_rate_opt(), None);
        assert_eq!(report.proven_unique_rate_opt(), None);
        assert_eq!(report.mean_pairwise_similarity_opt(), None);
        // Every distribution is no_data with NaN statistics,
        // not entropy 0 / effective categories 1.
        for dist in [
            &report.family,
            &report.shape,
            &report.size,
            &report.rule_kind_occurrence,
            &report.rule_kind_presence,
            &report.color_cells,
            &report.symbol_cells,
            &report.combo,
        ] {
            assert!(dist.no_data);
            assert_eq!(dist.total, 0);
            assert!(dist.entropy_bits.is_nan());
            assert!(dist.effective_categories.is_nan());
            assert!(dist.hhi.is_nan());
            assert!(dist.max_share.is_nan());
            assert_eq!(dist.top, None);
            assert!(dist.summary().starts_with("no_data"), "{}", dist.summary());
        }
        // Coverage stays factual: 0 of the known universe seen.
        assert_eq!(report.shape.coverage, Some(0.0));
        let summary = report.summary();
        assert!(summary.contains("no_data"), "{summary}");
        assert!(!summary.contains("dup_rate=0"), "{summary}");
        // Zero generation attempts: rates undefined, not 0.
        let stats = GenerationStats::default();
        assert!(stats.yield_rate().is_nan());
        assert!(stats.rejection_rate().is_nan());
    }

    #[test]
    fn singleton_similarity_is_no_data_not_dissimilar() {
        // One task compares zero pairs: similarity statistics
        // are undefined, while per-task rates stay real.
        let task = generate_propagation_task(&PropagationOptions {
            seed: Some(123),
            ..Default::default()
        })
        .unwrap()
        .unwrap();
        let report = diversity_report(std::slice::from_ref(&task));
        assert!(!report.no_data);
        assert_eq!(report.n_tasks, 1);
        assert_eq!(report.pairs_compared, 0);
        assert_eq!(report.duplicate_rate, 0.0);
        assert_eq!(report.proven_unique_rate, 1.0);
        assert_eq!(report.duplicate_rate_opt(), Some(0.0));
        for value in [
            report.mean_pairwise_similarity,
            report.max_pairwise_similarity,
            report.frac_pairs_over_0_8,
            report.frac_pairs_over_0_9,
        ] {
            assert!(
                value.is_nan(),
                "no-pair similarity must be NaN, got {value}"
            );
        }
        assert_eq!(report.mean_pairwise_similarity_opt(), None);
        assert!(report.mean_filled_fraction.is_finite());
        let summary = report.summary();
        assert!(
            summary.contains("similarity: no_data (pairs=0"),
            "{summary}"
        );
        assert!(!summary.contains("similarity: mean=0"), "{summary}");
        // The one observed family is a real single-category
        // distribution: entropy 0, HHI 1, not no_data.
        assert!(!report.family.no_data);
        assert_eq!(report.family.entropy_bits, 0.0);
        assert_eq!(report.family.hhi, 1.0);
    }

    #[test]
    fn non_empty_summary_fingerprint_unchanged() {
        // Byte-identical summary for a valid non-empty batch
        // with compared pairs, fingerprinted before the
        // no_data change (2026-12-20): FNV-1a over summary().
        let tasks: Vec<_> = [123u64, 124, 125, 126]
            .iter()
            .map(|&seed| {
                generate_propagation_task(&PropagationOptions {
                    seed: Some(seed),
                    ..Default::default()
                })
                .unwrap()
                .unwrap()
            })
            .collect();
        let report = diversity_report(&tasks);
        assert!(!report.no_data);
        assert_eq!(report.pairs_compared, 6);
        assert!(report.duplicate_rate.is_finite());
        assert!(report.mean_pairwise_similarity_opt().is_some());
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in report.summary().bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        assert_eq!(hash, 0x5c99_861b_8285_7364, "{}", report.summary());
    }

    #[test]
    fn held_out_partition_is_disjoint_by_construction() {
        let batch = generate_diverse_batch(&DiverseBatchOptions {
            count: 12,
            sizes: vec![9, 13],
            ..Default::default()
        })
        .unwrap();
        let (issued, held) = partition_held_out(&batch.tasks, 3, 0);
        assert_eq!(issued.len() + held.len(), batch.tasks.len());
        assert!(held_out_combo_report(&issued, &held).disjoint());
    }

    #[test]
    fn diverse_batch_is_deterministic_deduped_and_proven() {
        let opts = DiverseBatchOptions {
            seed: 42,
            count: 24,
            sizes: vec![9, 13, 17],
            ..Default::default()
        };
        let a = generate_diverse_batch(&opts).unwrap();
        let b = generate_diverse_batch(&opts).unwrap();
        let fp = |batch: &DiverseBatch| {
            batch
                .tasks
                .iter()
                .map(exact_fingerprint)
                .collect::<Vec<_>>()
        };
        assert_eq!(fp(&a), fp(&b), "same seed, same batch");
        assert_eq!(a.shortfall(), 0, "stats={:?}", a.stats);
        assert!(a.stats.accounting_ok());
        assert_eq!(a.report.duplicate_rate, 0.0);
        assert_eq!(a.report.proven_unique_rate, 1.0);
        assert!(a.tasks.iter().all(passes_privilege_gate));
        assert!(
            a.report.family.observed() >= 5,
            "family coverage: {}",
            a.report.family.summary()
        );
        assert!(a.report.max_pairwise_similarity <= opts.max_similarity + 1e-12);
        assert_eq!(
            a.report.color_cells.observed(),
            8,
            "palette rotation colours"
        );
        assert_eq!(
            a.report.symbol_cells.observed(),
            8,
            "palette rotation symbols"
        );
    }

    #[test]
    fn invalid_options_are_errors_not_panics() {
        for opts in [
            DiverseBatchOptions {
                count: 0,
                ..Default::default()
            },
            DiverseBatchOptions {
                families: vec!["nope".into()],
                ..Default::default()
            },
            DiverseBatchOptions {
                contents: vec!["triple".into()],
                ..Default::default()
            },
            DiverseBatchOptions {
                sizes: vec![0],
                ..Default::default()
            },
            DiverseBatchOptions {
                max_similarity: 1.5,
                ..Default::default()
            },
            DiverseBatchOptions {
                max_similarity: f64::NAN,
                ..Default::default()
            },
            DiverseBatchOptions {
                held_out_modulus: Some(0),
                ..Default::default()
            },
            // irregular+multi only: no legal strata.
            DiverseBatchOptions {
                families: vec!["irregular".into()],
                contents: vec!["multi".into()],
                ..Default::default()
            },
        ] {
            assert!(generate_diverse_batch(&opts).is_err(), "{opts:?}");
        }
    }

    #[test]
    fn space_bounds_are_exact_and_astronomical_at_moderate_sizes() {
        // 1x1, 1 colour, 1 symbol: empty or the one block = 2.
        let tiny = space_bounds(1, 1, 1, 1);
        assert!((tiny.log10_candidate_drawings - 2f64.log10()).abs() < 1e-12);
        assert!(!tiny.enumeration_exceeds(LOG10_ATOMS_OBSERVABLE_UNIVERSE));
        // Default palette 4c/4s = 17 choices per cell.
        // 9x9: 81*log10(17) = 99.7 > 80 (atoms), < 160 (ops).
        let nine = space_bounds(9, 9, 4, 4);
        assert!((nine.log10_candidate_drawings - 81.0 * 17f64.log10()).abs() < 1e-9);
        assert!(nine.enumeration_exceeds(LOG10_ATOMS_OBSERVABLE_UNIVERSE));
        assert!(!nine.enumeration_exceeds(LOG10_GENEROUS_UNIVERSE_OPS));
        // 13x13 default grid already exceeds even the generous
        // universe-operations budget; 33x33 exceeds it by >1000
        // orders of magnitude.
        let thirteen = space_bounds(13, 13, 4, 4);
        assert!(thirteen.enumeration_exceeds(LOG10_GENEROUS_UNIVERSE_OPS));
        let big = space_bounds(33, 33, 4, 4);
        assert!(big.margin_over_universe_ops > 1000.0, "{}", big.summary());
        // Monotonic in size and palette; degenerate palette safe.
        assert!(
            space_bounds(13, 13, 8, 8).log10_candidate_drawings > thirteen.log10_candidate_drawings
        );
        assert_eq!(space_bounds(5, 5, 0, 0).log10_candidate_drawings, 0.0);
        // Rule-kind subsets: 2^11.
        assert!((thirteen.log10_rule_kind_subsets - 2048f64.log10()).abs() < 1e-12);
    }

    #[test]
    fn strata_expansion_multiplies_without_diluting_privileges() {
        let families: Vec<String> = PROPAGATION_FAMILIES.iter().map(|s| s.to_string()).collect();
        let contents = vec!["single".to_string(), "multi".to_string()];
        // symmetry/tiling/pyramid: 2 contents; irregular: 1;
        // combined two: 1 each => 9 family-content pairs.
        assert_eq!(strata_count(&families, &contents, &[9, 13, 17, 21, 25]), 45);
        assert_eq!(strata_count(&families, &contents, &[9]), 9);
    }

    #[test]
    fn rectangular_strata_and_uncovered_gaps_are_explicit() {
        let batch = generate_diverse_batch(&DiverseBatchOptions {
            seed: 5,
            count: 18,
            size_pairs: vec![(9, 13), (17, 11), (21, 9)],
            ..Default::default()
        })
        .unwrap();
        assert_eq!(batch.shortfall(), 0, "{:?}", batch.failed_strata);
        assert!(batch.tasks.iter().all(|t| t.width != t.height));
        assert_eq!(batch.report.size.observed(), 3);
        assert!(batch.tasks.iter().all(passes_privilege_gate));
        // Coverage gaps are named, and partition the universe.
        let missing = uncovered_rule_kinds(&batch.tasks);
        assert_eq!(
            missing.len() + batch.report.rule_kind_presence.observed(),
            RULE_KINDS.len()
        );
        assert!(uncovered_families(&batch.tasks).len() <= 1);
    }

    #[test]
    fn extra_rule_kinds_close_the_coverage_gap_without_weakening_the_gate() {
        let batch = generate_diverse_batch(&DiverseBatchOptions {
            seed: 20261219,
            count: 48,
            sizes: vec![9, 13, 17],
            ..Default::default()
        })
        .unwrap();
        assert_eq!(batch.shortfall(), 0, "stats={:?}", batch.stats);
        assert!(batch.stats.accounting_ok());
        // The measured 8/11 cap is closed at batch level.
        assert_eq!(
            uncovered_rule_kinds(&batch.tasks),
            Vec::<&str>::new(),
            "presence: {}",
            batch.report.rule_kind_presence.summary()
        );
        assert_eq!(batch.report.rule_kind_presence.observed(), RULE_KINDS.len());
        assert_eq!(batch.report.proven_unique_rate, 1.0);
        assert_eq!(batch.report.duplicate_rate, 0.0);
        let presence = |kind: &str| {
            batch
                .tasks
                .iter()
                .filter(|t| t.rules.iter().any(|r| r.kind == kind))
                .count()
        };
        // percentage is derivable for every content; mixed and
        // adjacency_require are conditional but must occur.
        assert_eq!(presence("percentage"), batch.tasks.len());
        assert!(presence("mixed") > 0, "mixed never emitted");
        assert!(
            presence("adjacency_require") > 0,
            "adjacency_require never emitted"
        );
        assert!(presence("count") > 0, "count kind lost in substitution");
        for task in &batch.tasks {
            assert!(passes_privilege_gate(task), "{}", task.task_id);
            assert!(task.position_rule_fraction < 0.5);
            assert!(!task.prompt.contains(&task.task_id));
            assert!(!task.prompt.contains("TASK "));
            assert!(!task.prompt.contains("SEED "));
            // mixed only where two values of a target are used.
            if task.rules.iter().any(|r| r.kind == "mixed") {
                assert!(
                    task.ideal.colors_used().len() >= 2 || task.ideal.symbols_used().len() >= 2,
                    "{}",
                    task.task_id
                );
            }
            // Percentages exact on the ideal.
            let total = task.ideal.n_filled() as i64;
            for r in &task.rules {
                if r.kind == "percentage" {
                    let p: i64 = r.get("p").parse().unwrap();
                    assert_eq!((p * total) % 100, 0, "{} {r:?}", task.task_id);
                }
                if r.kind == "mixed" {
                    let p2: i64 = r.get("p2").parse().unwrap();
                    let n1: i64 = r.get("n1").parse().unwrap();
                    assert_eq!((p2 * (total - n1)) % 100, 0, "{} {r:?}", task.task_id);
                }
            }
        }
        // Opt-out reproduces the old gap exactly: the three
        // kinds are absent, everything else still gated.
        let plain = generate_diverse_batch(&DiverseBatchOptions {
            seed: 20261219,
            count: 24,
            sizes: vec![9, 13],
            extra_rule_kinds: false,
            ..Default::default()
        })
        .unwrap();
        assert_eq!(plain.shortfall(), 0, "stats={:?}", plain.stats);
        for kind in ["percentage", "mixed", "adjacency_require"] {
            assert!(
                uncovered_rule_kinds(&plain.tasks).contains(&kind),
                "{kind} leaked into opt-out batch"
            );
        }
        assert!(plain.tasks.iter().all(passes_privilege_gate));
    }

    #[test]
    fn held_out_reservation_learns_blocked_strata() {
        let batch = generate_diverse_batch(&DiverseBatchOptions {
            seed: 20261218,
            count: 60,
            held_out_modulus: Some(4),
            ..Default::default()
        })
        .unwrap();
        assert_eq!(batch.shortfall(), 0, "{:?}", batch.stats);
        assert!(batch.stats.rejected_held_out > 0);
        // Before stratum learning this cost ~10 attempts/task.
        assert!(
            batch.stats.attempted < 4 * 60,
            "attempted={} stats={:?}",
            batch.stats.attempted,
            batch.stats
        );
        assert!(batch
            .tasks
            .iter()
            .all(|t| !is_held_out_combo(&parameter_combo(t), 4, 0)));
    }

    fn forged_task() -> Task {
        use engine_core::blocks::{Block, Drawing};
        use engine_core::program::Rule;
        // Ideal satisfies the only rule, but the rule has many
        // solutions: unique/propagation/position-fraction fields
        // are forged claims, not evidence.
        let ideal = Drawing::from_cells(
            3,
            3,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(1, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
            ],
        );
        let mut task = Task::new(
            "FORGED",
            0,
            3,
            3,
            "irregular",
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "3"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        task.unique = true;
        task.uniqueness_method = "propagation".into();
        task.position_rule_fraction = -1.0;
        task.description = "forged".into();
        task
    }

    #[test]
    fn forged_privilege_claims_do_not_pass_the_gate() {
        assert!(!passes_privilege_gate(&forged_task()));
        // A bare unique flag with no recognised method is not a
        // proven-unique rate either.
        let mut bare = forged_task();
        bare.uniqueness_method = "unproven".into();
        bare.position_rule_fraction = 0.0;
        assert_eq!(diversity_report(&[bare]).proven_unique_rate, 0.0);
    }

    #[test]
    fn corrupt_distributions_and_rates_stay_in_bounds() {
        // Huge counts: no overflow panic, entropy still exact.
        assert!((shannon_entropy_bits(&[usize::MAX, usize::MAX]) - 1.0).abs() < 1e-9);
        assert!((herfindahl(&[usize::MAX, usize::MAX]) - 0.5).abs() < 1e-9);
        // Bogus categories beyond the universe cannot push
        // coverage / normalised entropy above 1.
        let mut task = forged_task();
        task.rules = (0..12)
            .map(|i| engine_core::program::Rule {
                kind: format!("bogus{i}"),
                params: Vec::new(),
            })
            .collect();
        task.position_rule_fraction = f64::NAN;
        let report = diversity_report(&[task]);
        assert!(report.rule_kind_presence.coverage.unwrap() <= 1.0);
        assert!(report.rule_kind_presence.normalized_entropy <= 1.0);
        assert!(report.mean_position_rule_fraction.is_finite());
        assert!(report.mean_filled_fraction <= 1.0);
        // Hand-built corrupt stats cannot claim yield above 1.
        let stats = GenerationStats {
            attempted: 1,
            issued: 5,
            ..Default::default()
        };
        assert!(stats.yield_rate() <= 1.0);
        assert!(!stats.accounting_ok());
    }

    #[test]
    fn empty_held_out_side_counts_are_exposed_not_hidden() {
        // disjoint() is an overlap check (a partition may
        // legitimately reserve nothing); the empty side must be
        // visible in the counts, never hidden behind the bool.
        let task = forged_task();
        let report = held_out_combo_report(std::slice::from_ref(&task), &[]);
        assert_eq!(report.held_out_combos, 0);
        assert_eq!(report.issued_combos, 1);
        assert!(report.no_data);
        assert!(report.leakage_rate.is_nan());
        assert_eq!(report.leakage_rate_opt(), None);
        assert!(
            report.summary().contains("leakage=no_data"),
            "{}",
            report.summary()
        );
        let report = held_out_combo_report(&[], &[task]);
        assert_eq!(report.issued_combos, 0);
        assert_eq!(report.held_out_combos, 1);
        // Held-out present, issued empty: 0 is factual.
        assert!(!report.no_data);
        assert_eq!(report.leakage_rate, 0.0);
        assert_eq!(report.leakage_rate_opt(), Some(0.0));
    }

    fn fnv_20261220(s: &str) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }
    fn bare_nonfinite_20261220(s: &str) -> bool {
        s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
            .any(|t| t == "NaN" || t == "inf" || t == "-inf")
    }

    fn dist_fixture_20261220() -> Distribution {
        Distribution {
            counts: vec![("a".into(), 3), ("b".into(), 1)],
            total: 4,
            no_data: false,
            entropy_bits: 0.8112781244591328,
            normalized_entropy: 0.8112781244591328,
            effective_categories: 1.7547653506033232,
            hhi: 0.625,
            max_share: 0.75,
            top: Some("a".into()),
            coverage: Some(0.5),
            universe_size: Some(4),
        }
    }
    fn report_fixture_20261220() -> DiversityReport {
        let d = dist_fixture_20261220();
        DiversityReport {
            n_tasks: 4,
            no_data: false,
            n_unique_exact: 3,
            duplicate_tasks: 1,
            duplicate_rate: 0.25,
            n_unique_structural: 3,
            n_unique_combos: 3,
            family: d.clone(),
            shape: d.clone(),
            size: d.clone(),
            rule_kind_occurrence: d.clone(),
            rule_kind_presence: d.clone(),
            color_cells: d.clone(),
            symbol_cells: d.clone(),
            combo: d,
            mean_pairwise_similarity: 0.4,
            max_pairwise_similarity: 0.9,
            frac_pairs_over_0_8: 0.16666666666666666,
            frac_pairs_over_0_9: 0.0,
            pairs_compared: 6,
            mean_filled_fraction: 0.32,
            proven_unique_rate: 0.75,
            mean_position_rule_fraction: 0.125,
        }
    }
    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = [
            dist_fixture_20261220().summary(),
            report_fixture_20261220().summary(),
            HeldOutComboReport {
                leakage_rate: 0.25,
                no_data: false,
                issued_combos: 4,
                held_out_combos: 4,
                overlapping_combos: vec!["x".into()],
            }
            .summary(),
            space_bounds(5, 5, 4, 4).summary(),
            ThinkingCostSeparation {
                engine_cells: 25,
                engine_rules: 10,
                log10_enumeration_space: 31.5,
                position_rule_fraction: 0.125,
            }
            .summary(),
        ]
        .join("\n");
        assert_eq!(
            (s.len(), fnv_20261220(&s)),
            (1457, 5852296993188518226),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_summary_renders_no_data_20261220() {
        let mut d = dist_fixture_20261220();
        d.entropy_bits = f64::NAN;
        d.max_share = f64::INFINITY;
        d.coverage = Some(f64::NAN);
        assert_eq!(d.entropy_bits_opt(), None);
        assert_eq!(d.max_share_opt(), None);
        let s = d.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("H=no_data"), "{s}");
        let mut r = report_fixture_20261220();
        r.duplicate_rate = f64::NAN;
        r.mean_pairwise_similarity = f64::INFINITY;
        r.mean_filled_fraction = f64::INFINITY;
        r.proven_unique_rate = f64::NEG_INFINITY;
        assert_eq!(r.duplicate_rate_opt(), None);
        assert_eq!(r.mean_filled_fraction_opt(), None);
        let s = r.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("dup_rate=no_data"), "{s}");
        assert!(s.contains("mean_filled_fraction=no_data"), "{s}");
        let held = HeldOutComboReport {
            leakage_rate: f64::NAN,
            no_data: false,
            issued_combos: 4,
            held_out_combos: 4,
            overlapping_combos: vec![],
        };
        assert_eq!(held.leakage_rate_opt(), None);
        let s = held.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("leakage=no_data"), "{s}");
        let mut bounds = space_bounds(5, 5, 4, 4);
        bounds.log10_candidate_drawings = f64::NAN;
        bounds.margin_over_atoms = f64::INFINITY;
        let s = bounds.summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("candidates=no_data"), "{s}");
        let s = ThinkingCostSeparation {
            engine_cells: 25,
            engine_rules: 10,
            log10_enumeration_space: f64::INFINITY,
            position_rule_fraction: f64::NAN,
        }
        .summary();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("10^no_data"), "{s}");
        assert!(s.contains("fraction=no_data"), "{s}");
    }
}
