//! Mosaic: the universal constructive generation core
//! (Mohamed, 2026-12-18).
//!
//! **The soul layer.** This module is not one more test family.
//! It is the general generation core of the engine: a
//! [`Mechanism`] trait and [`MechanismRegistry`] that produce,
//! in one simultaneous act, a question and its one proven
//! solution, with no stereotyped pattern and no hidden initial
//! assumptions. Every other track mounts on top of this core
//! instead of re-inventing generation: the noise track mounts
//! as [`NoiseMount`] (a corrupted copy of a core grid must be
//! restored from the core rules), the relational track mounts
//! as [`RelationalMount`] (derived interlocking relations over
//! a core grid), and the glyph/word track mounts as
//! [`GlyphWordMount`] (the woven phrase must be recovered with
//! the grid). The same mounting pattern is how future problems
//! join the engine: pick a mechanism, state a mount, inherit
//! the uniqueness certificate. That shared core — one
//! constructive algorithm giving the engine its soul and real
//! value — is what the tracks have in common; a track that
//! generated its own tasks privately would drift from the
//! fixed ruler.
//!
//! **Why not a single anchor.** A single-anchor relational
//! pattern is one stereotyped skeleton: learn the skeleton and
//! the measurement collapses. Mosaic therefore has eight
//! diverse constructive mechanism families — tiling-motif,
//! symmetry-orbit, path/thread, region-partition, word-weave,
//! glyph-shape stamp, arithmetic-progression lattice and
//! nested-frame — each a different way a whole grid is forced
//! by stated dynamic rules. Symbols, Latin letters, Arabic
//! letters, words, shape glyphs, colours and a woven text
//! phrase are interwoven in one grid in every mechanism: the
//! mechanism decides *where* each class sits, a colour law
//! interlocks colour with position and class, and a weave law
//! overwrites one mechanism-chosen class, in reading order,
//! with the letters of a Latin+Arabic phrase. Neither law can
//! be solved without the mechanism, and the mechanism cannot
//! be rendered without both laws.
//!
//! **Uniqueness, by construction, no brute force — and now
//! gated by independent certificate verification.** A
//! mechanism chooses a [`Recipe`] from the seed; the grid is
//! `reconstruct(recipe)`, a deterministic cellwise function,
//! and the prompt states the full recipe as numbered rules.
//! Before any task may carry `unique: true` (core build,
//! every mount, the extension face), [`verify_core_certificate`]
//! must pass: the recipe is structurally well-formed (no
//! panics, no unstated clipping), a second, independently
//! written implementation of the recipe semantics
//! ([`independent_grid`]: folded symmetry representatives,
//! thread-coverage instead of thread-painting, prefix-count
//! weave rank instead of a streaming counter, Horner-form
//! arithmetic) reconstructs the identical grid, reconstruction
//! and rule-stating are deterministic, every recipe essential
//! (mechanism law parameters, glyphs, phrase, overlay class,
//! colour coefficients and palette order) is present verbatim
//! in the stated rules with no placeholder leakage, every
//! cell admits exactly one token from the full candidate
//! universe under the decomposed colour/glyph laws
//! (singleton), and single-cell mutations are rejected —
//! exhaustively at size <= 16, deterministically sampled
//! (corners, edges, centre, overlay cells, stride sample)
//! above that. Failure is a loud error; a task whose
//! certificate does not verify is never emitted as unique.
//!
//! **Honest boundary vs the Lean claims**
//! (`lean/MosaicExplosion.lean`, `lean/DiverseGeneration.lean`).
//! Lean proves, for an abstract choice family, forced
//! reconstruction uniqueness, injectivity in the choices and
//! `A^k` pairwise-distinct witnesses, plus refutations
//! (non-functional law, duplicate options, violated interlock,
//! repeated ideals). This module is a concrete, bounded
//! instance, not that family: at fixed size/level the recipe
//! space here is finite (seed, glyph/palette pools,
//! [`MAX_SIZE`]), seed-to-grid injectivity is NOT proven
//! (collisions are possible; batches reject duplicates and
//! canonical duplicates, and [`diversity_metrics`] measures
//! distinct/canonical-distinct grids, entropies and dominant
//! shares empirically), and mechanism families are not proven
//! disjoint. The certificate verifies uniqueness relative to
//! the recipe semantics formalised in Rust and checks that
//! every recipe essential is stated in the prompt; that the
//! English rule text means exactly those semantics remains a
//! human-audited assumption, not a machine proof — there is
//! no prompt parser. Explosion/distinctness therefore stay
//! conditional/empirical here, exactly as the Lean files'
//! own boundary states.
//!
//! **Anti-stereotypy.** Mechanism, glyphs, palette, colour
//! coefficients, phrase and every recipe parameter are drawn
//! from the seed; [`diversity_metrics`] measures the resulting
//! distribution across seeds/mechanisms (distinct grids,
//! dominant mechanism/glyph/row shares, entropies, pairwise
//! Hamming distance) and [`generate_diverse_batch`] refuses to
//! emit a batch in which one mechanism dominates. A dominant
//! pattern is treated as a defect, measured, and rejected —
//! never assumed away.
//!
//! **Minimal explicit assumptions** (the complete list; each
//! mechanism also states its own via
//! [`Mechanism::assumptions`]):
//! 1. The grid is square; rows/columns count from 0 in rules.
//! 2. A cell token is one colour letter + one glyph character,
//!    cells separated by single spaces, one row per line.
//! 3. The prompt states the full recipe; uniqueness is
//!    relative to those stated rules, nothing unstated.
//! 4. Arabic letters are written in stored (logical) order,
//!    left to right, exactly as listed in the rules.
//! 5. Generation is deterministic in the seed (engine RNG);
//!    the seed itself is never shown to the tested model.
//! 6. No claim is made here that success equals general
//!    intelligence; that identification stays conditional on
//!    the engine's named premise (hH), as elsewhere.

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use std::collections::{BTreeMap, HashSet};

/// Loud safety bound on grid side (allocation guard, not a
/// difficulty cap; level keeps growing via classes, palette,
/// phrase and mechanism parameters).
pub const MAX_SIZE: usize = 64;
/// Smallest grid any mechanism can force.
pub const MIN_SIZE: usize = 5;

const SYMBOLS: [char; 12] = ['+', '#', '@', '%', '&', '*', '=', '~', '^', '!', '?', '$'];
const SHAPES: [char; 10] = ['▲', '●', '■', '◆', '★', '♥', '♦', '♣', '♠', '✚'];
const LATIN: [char; 26] = [
    'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'K', 'L', 'M', 'N', 'P', 'Q', 'R', 'S', 'T', 'U', 'V',
    'W', 'X', 'Y', 'Z', 'J', 'I', 'O',
];
const ARABIC: [char; 28] = [
    'ب', 'ت', 'ث', 'ج', 'ح', 'خ', 'د', 'ذ', 'ر', 'ز', 'س', 'ش', 'ص', 'ض', 'ط', 'ظ', 'ع', 'غ', 'ف',
    'ق', 'ك', 'ل', 'م', 'ن', 'ه', 'و', 'ي', 'ا',
];
const DIGITS: [char; 10] = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'];
const COLOUR_NAMES: [(char, &str); 8] = [
    ('R', "red"),
    ('G', "green"),
    ('B', "blue"),
    ('Y', "yellow"),
    ('P', "purple"),
    ('W', "white"),
    ('O', "orange"),
    ('C', "cyan"),
];
const LATIN_WORDS: [&str; 12] = [
    "orbit", "mosaic", "thread", "signal", "garden", "mirror", "cipher", "harbor", "velvet",
    "quartz", "lantern", "meadow",
];
const ARABIC_WORDS: [&str; 10] = [
    "نور", "قمر", "شمس", "بحر", "نجم", "سلام", "حلم", "كتاب", "زهر", "باب",
];

/// Specification handed to a mechanism: grid side and level.
/// Level drives class count, palette width and phrase length;
/// size is manual or derived from level by the extension.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreSpec {
    /// Grid side (square).
    pub size: usize,
    /// Difficulty level (unbounded; infeasibility is loud).
    pub level: usize,
}

/// The full generative recipe of one core task. The prompt
/// states every field as rules; [`reconstruct`] is the forced
/// deterministic function from recipe to grid, which is the
/// uniqueness certificate.
#[derive(Clone, Debug, PartialEq)]
pub struct Recipe {
    /// Mechanism family id, e.g. `tiling-motif`.
    pub mechanism: String,
    /// Grid side.
    pub size: usize,
    /// Level the recipe was drawn at.
    pub level: usize,
    /// Number of mechanism classes.
    pub classes: usize,
    /// Colour palette (letters), in law order.
    pub palette: Vec<char>,
    /// Colour-law row coefficient.
    pub colour_a: usize,
    /// Colour-law column coefficient.
    pub colour_b: usize,
    /// Woven phrase (Latin word, Arabic word, Latin word).
    pub phrase: String,
    /// Mechanism class overwritten by the phrase weave.
    pub overlay_class: usize,
    /// Mechanism-specific parameters.
    pub payload: Payload,
}

/// Mechanism-specific recipe parameters. Every variant is
/// stated verbatim in the prompt rules.
#[derive(Clone, Debug, PartialEq)]
pub enum Payload {
    /// Repeating motif of classes, optionally mirror-flipped on
    /// alternate tiles.
    Tiling {
        /// Motif rows of class indices.
        motif: Vec<Vec<usize>>,
        /// Glyph per class.
        glyphs: Vec<char>,
        /// Row offset into the motif.
        off_r: usize,
        /// Column offset into the motif.
        off_c: usize,
        /// Mirror the motif horizontally on odd tiles.
        flip_alternate: bool,
    },
    /// Dihedral symmetry orbits: class is an arithmetic
    /// function of the orbit's canonical representative.
    Symmetry {
        /// Glyph per class.
        glyphs: Vec<char>,
        /// Representative-row coefficient.
        a: usize,
        /// Representative-column coefficient.
        b: usize,
        /// Constant term.
        d: usize,
    },
    /// Monotone threads spelling words over an arithmetic
    /// background.
    Path {
        /// Background glyph per background class.
        bg_glyphs: Vec<char>,
        /// Background row coefficient.
        bg_a: usize,
        /// Background column coefficient.
        bg_b: usize,
        /// Threads: (start row, start col, step string over
        /// E/S/W/N, word spelled along the thread).
        threads: Vec<(usize, usize, String, String)>,
    },
    /// Voronoi regions around stated seed cells.
    Region {
        /// (row, col, glyph) per region; class = region index.
        seeds: Vec<(usize, usize, char)>,
    },
    /// Rows spell cycling words with per-row shifts.
    WordWeave {
        /// Words cycled by row (Latin and Arabic mixed).
        words: Vec<String>,
        /// Shift row coefficient.
        shift_a: usize,
        /// Shift constant.
        shift_b: usize,
        /// Separator glyphs (symbol, shape, digit) woven
        /// between word letters.
        sep_glyphs: Vec<char>,
        /// Separator period in columns.
        sep_every: usize,
        /// Separator column offset.
        sep_offset: usize,
    },
    /// A shape bitmap stamped on a lattice.
    Stamp {
        /// Bitmap rows over `#`/`.`, stated verbatim.
        bitmap: Vec<String>,
        /// Lattice spacing (bitmap side + gap).
        spacing: usize,
        /// Lattice row offset.
        off_r: usize,
        /// Lattice column offset.
        off_c: usize,
        /// Glyphs for stamped cells, by stamp parity.
        glyph_on: [char; 2],
        /// Glyphs for unstamped cells, by (row+col) parity.
        glyph_off: [char; 2],
    },
    /// Quadratic arithmetic-progression lattice modulo m.
    Arithmetic {
        /// Glyph per class.
        glyphs: Vec<char>,
        /// Coefficients of r^2, c^2, r*c, r, c, constant.
        coeff: [usize; 6],
        /// Modulus = class count.
        modulus: usize,
    },
    /// Concentric frames with a diagonal twist.
    Nested {
        /// Glyph per class (frame layer modulo classes).
        glyphs: Vec<char>,
        /// Every `twist`-th anti-diagonal shifts the class by 1.
        twist: usize,
    },
}

/// One task produced by the core: recipe, forced grid, stated
/// rules and certificate. Mounts turn this into track problems.
#[derive(Clone, Debug, PartialEq)]
pub struct CoreTask {
    /// Seed that drew the recipe (engine-private).
    pub seed: u64,
    /// The full recipe stated in the rules.
    pub recipe: Recipe,
    /// The one forced grid (colour+glyph tokens).
    pub grid: Vec<Vec<String>>,
    /// Numbered rule lines stating the recipe.
    pub rules: Vec<String>,
    /// Uniqueness certificate description.
    /// Count: certificate.
    pub certificate: String,
}

impl CoreTask {
    /// The ideal answer text: grid lines, space-separated.
    pub fn ideal(&self) -> String {
        self.grid
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

/// A constructive mechanism family of the core. Implementors
/// choose a recipe from the seed; the core reconstructs the
/// grid and states the rules, so every mechanism inherits the
/// same uniqueness certificate and mounting surface.
pub trait Mechanism: Send + Sync {
    /// Stable mechanism id, e.g. `tiling-motif`.
    fn id(&self) -> &'static str;
    /// One-line description of the constructive idea.
    fn description(&self) -> &'static str;
    /// Minimal explicit assumptions of this mechanism.
    fn assumptions(&self) -> &'static [&'static str];
    /// Smallest grid this mechanism can force.
    fn min_size(&self) -> usize;
    /// Draw the recipe for `seed` under `spec`. Infeasible
    /// specifications are loud errors, never silent fallbacks.
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String>;
    /// Build the full core task (recipe + forced grid + rules).
    fn build(&self, seed: u64, spec: CoreSpec) -> Result<CoreTask, String> {
        if spec.size < self.min_size() {
            return Err(format!(
                "mechanism {} is infeasible at size {}: minimum size is {}",
                self.id(),
                spec.size,
                self.min_size()
            ));
        }
        if spec.size > MAX_SIZE {
            return Err(format!(
                "size {} exceeds loud safety bound {MAX_SIZE} (allocation guard, not a difficulty cap)",
                spec.size
            ));
        }
        // Deterministic redraw invariant: a recipe whose
        // formula never reaches a category-carrying class
        // (e.g. a symmetry formula hitting only two classes)
        // is redrawn from the next seed in a fixed sequence,
        // bounded and loud on exhaustion. This selects
        // parameters; uniqueness never depends on search.
        let mut recipe = None;
        for attempt in 0..128u64 {
            let draw_seed = seed.wrapping_add(attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let mut candidate = self.recipe(draw_seed, spec)?;
            finish_recipe(draw_seed, &mut candidate);
            let (symbol, shape, latin, arabic) = categories_present(&candidate);
            if symbol && shape && latin && arabic {
                recipe = Some(candidate);
                break;
            }
        }
        let recipe = recipe.ok_or_else(|| {
            format!(
                "mechanism {} could not draw a recipe interweaving symbol+shape+Latin+Arabic in 128 deterministic attempts at size {} level {}; refusing to emit a category-poor grid",
                self.id(),
                spec.size,
                spec.level
            )
        })?;
        let grid = reconstruct(&recipe);
        let mut core = CoreTask {
            seed,
            rules: describe_recipe(&recipe),
            certificate: String::new(),
            recipe,
            grid,
        };
        // Certificate gate: `unique` is earned, never asserted.
        // A recipe/grid/rules triple that does not pass
        // independent verification is refused loudly here, so
        // no mount or extension task can inherit an unproven
        // uniqueness claim from this core.
        let report = verify_core_certificate(&core).map_err(|error| {
            format!(
                "mechanism {} certificate verification failed; refusing to emit task as unique: {error}",
                core.recipe.mechanism
            )
        })?;
        core.certificate = format!(
            "forced-reconstruction: grid = reconstruct(recipe) cellwise for mechanism {}; independent certificate verified: {} cells singleton under recipe semantics, {} single-cell mutations rejected ({}), {} prompt essentials stated, two implementations and repeated reconstruction agree deterministically (no search in generation)",
            core.recipe.mechanism,
            report.singleton_cells,
            report.mutations_rejected,
            report.mutation_mode,
            report.essentials_checked
        );
        Ok(core)
    }
}

/// Registry of mechanism families: the core's catalogue.
/// Tracks and the extension resolve mechanisms through here,
/// so a new family joins every track at once.
pub struct MechanismRegistry {
    mechanisms: Vec<Box<dyn Mechanism>>,
}

impl MechanismRegistry {
    /// Empty registry.
    pub fn new() -> Self {
        MechanismRegistry {
            mechanisms: Vec::new(),
        }
    }

    /// Registry with all eight built-in mechanism families.
    pub fn with_builtins() -> Self {
        let mut registry = MechanismRegistry::new();
        for mechanism in builtin_mechanisms() {
            // Built-in ids are distinct by construction.
            let _ = registry.register(mechanism);
        }
        registry
    }

    /// Register a mechanism; duplicate ids are rejected loudly.
    pub fn register(&mut self, mechanism: Box<dyn Mechanism>) -> Result<(), String> {
        if self.get(mechanism.id()).is_some() {
            return Err(format!(
                "mechanism {:?} is already registered",
                mechanism.id()
            ));
        }
        self.mechanisms.push(mechanism);
        Ok(())
    }

    /// Look up a mechanism by id.
    pub fn get(&self, id: &str) -> Option<&dyn Mechanism> {
        self.mechanisms
            .iter()
            .find(|m| m.id() == id)
            .map(|m| m.as_ref())
    }

    /// Registered mechanism ids, in registration order.
    pub fn ids(&self) -> Vec<&'static str> {
        self.mechanisms.iter().map(|m| m.id()).collect()
    }

    /// Build a core task. `mechanism` is an id or `auto`
    /// (seed-drawn, the anti-stereotypy default).
    pub fn generate(&self, seed: u64, mechanism: &str, spec: CoreSpec) -> Result<CoreTask, String> {
        let id = if mechanism == "auto" {
            let mut rng = PyRandom::new(seed ^ 0x4D4F_5341_4943_4155);
            self.mechanisms[rng.randbelow(self.mechanisms.len() as u64) as usize].id()
        } else {
            mechanism
        };
        let mechanism = self.get(id).ok_or_else(|| {
            format!(
                "unknown mechanism {id:?} (expected auto or one of: {})",
                self.ids().join(", ")
            )
        })?;
        mechanism.build(seed, spec)
    }
}

impl Default for MechanismRegistry {
    fn default() -> Self {
        Self::with_builtins()
    }
}

fn builtin_mechanisms() -> Vec<Box<dyn Mechanism>> {
    vec![
        Box::new(TilingMotif),
        Box::new(SymmetryOrbit),
        Box::new(PathThread),
        Box::new(RegionPartition),
        Box::new(WordWeave),
        Box::new(GlyphStamp),
        Box::new(ArithmeticLattice),
        Box::new(NestedFrame),
    ]
}

/// All built-in mechanism ids.
pub fn mechanism_ids() -> Vec<&'static str> {
    MechanismRegistry::with_builtins().ids()
}

// ---------- shared recipe drawing ----------

fn classes_for(level: usize) -> usize {
    (3 + level / 3).min(9)
}

fn pick_glyphs(rng: &mut PyRandom, count: usize) -> Vec<char> {
    // One glyph from each category first (symbol, shape, Latin,
    // Arabic), then a shuffled mixed pool: every task interweaves
    // all categories, but which glyphs is seed-drawn.
    // Symbol and shape first: the woven phrase always supplies
    // Latin+Arabic letters, so even a 2-3 glyph mechanism
    // interweaves every category. Latin/Arabic heads follow in
    // seed-drawn order.
    let mut letters = vec![*rng.choice(&LATIN), *rng.choice(&ARABIC)];
    rng.shuffle(&mut letters);
    let mut heads = vec![*rng.choice(&SYMBOLS), *rng.choice(&SHAPES)];
    heads.extend(letters);
    let mut pool: Vec<char> = SYMBOLS
        .iter()
        .chain(SHAPES.iter())
        .chain(LATIN.iter())
        .chain(ARABIC.iter())
        .chain(DIGITS.iter())
        .copied()
        .collect();
    rng.shuffle(&mut pool);
    let mut out: Vec<char> = Vec::new();
    for glyph in heads.into_iter().chain(pool) {
        if out.len() >= count {
            break;
        }
        if !out.contains(&glyph) {
            out.push(glyph);
        }
    }
    out
}

fn common(seed: u64, spec: CoreSpec, mechanism: &str, classes: usize) -> (PyRandom, Recipe) {
    let mut rng = PyRandom::new(seed ^ 0x4D4F_5341_4943_0001 ^ (mechanism.len() as u64) << 32);
    let palette_len = (3 + spec.level / 4).min(COLOUR_NAMES.len());
    let mut colours: Vec<char> = COLOUR_NAMES.iter().map(|(c, _)| *c).collect();
    rng.shuffle(&mut colours);
    colours.truncate(palette_len);
    let phrase = format!(
        "{} {} {}",
        rng.choice(&LATIN_WORDS),
        rng.choice(&ARABIC_WORDS),
        rng.choice(&LATIN_WORDS)
    );
    // Colour coefficients both nonzero and coprime-ish to the
    // palette so colour is neither constant nor striped.
    let coeff = |rng: &mut PyRandom| loop {
        let v = 1 + rng.randbelow(5) as usize;
        if !v.is_multiple_of(palette_len) {
            break v;
        }
    };
    let colour_a = coeff(&mut rng);
    let colour_b = coeff(&mut rng);
    let recipe = Recipe {
        mechanism: mechanism.to_string(),
        size: spec.size,
        level: spec.level,
        classes,
        palette: colours,
        colour_a,
        colour_b,
        phrase,
        overlay_class: 0, // chosen in finish_recipe from the base layer
        payload: Payload::Nested {
            glyphs: Vec::new(),
            twist: 0,
        },
    };
    (rng, recipe)
}

/// Choose the weave overlay class from the actual base layer:
/// a class frequent enough to carry the phrase, preferring one
/// whose removal still leaves symbol+shape+Latin+Arabic in the
/// final grid. Deterministic in the seed.
fn categories_present(recipe: &Recipe) -> (bool, bool, bool, bool) {
    let grid = reconstruct(recipe);
    let glyphs: HashSet<char> = grid
        .iter()
        .flatten()
        .filter_map(|token| token.chars().nth(1))
        .collect();
    let has = |pool: &[char]| glyphs.iter().any(|g| pool.contains(g));
    (
        has(&SYMBOLS),
        has(&SHAPES),
        // Latin letters appear as uppercase glyphs and as
        // lowercase word/phrase letters.
        glyphs.iter().any(|g| g.is_ascii_alphabetic()),
        has(&ARABIC),
    )
}

/// Mutable glyph slot for a class, where the payload stores
/// one glyph per class (used only by the category repair in
/// `finish_recipe`, before rules are stated).
fn glyph_slot(recipe: &mut Recipe, class: usize) -> Option<&mut char> {
    match &mut recipe.payload {
        Payload::Tiling { glyphs, .. }
        | Payload::Symmetry { glyphs, .. }
        | Payload::Arithmetic { glyphs, .. }
        | Payload::Nested { glyphs, .. } => glyphs.get_mut(class),
        Payload::Region { seeds } => seeds.get_mut(class).map(|seed| &mut seed.2),
        Payload::Path { bg_glyphs, .. } => bg_glyphs.get_mut(class),
        Payload::Stamp {
            glyph_on,
            glyph_off,
            ..
        } => match class {
            0 | 1 => glyph_off.get_mut(class),
            2 | 3 => glyph_on.get_mut(class - 2),
            _ => None,
        },
        Payload::WordWeave { .. } => None,
    }
}

fn finish_recipe(seed: u64, recipe: &mut Recipe) {
    let base = base_layer(recipe);
    let mut counts = BTreeMap::new();
    for row in &base {
        for (_, class) in row {
            *counts.entry(*class).or_insert(0usize) += 1;
        }
    }
    // Frequent classes first (phrase needs room), then the
    // rest; order within each group is seed-drawn.
    let mut rng = PyRandom::new(seed ^ 0x4D4F_5341_4943_0E57);
    let mut frequent: Vec<usize> = counts
        .iter()
        .filter(|(_, n)| **n >= recipe.size)
        .map(|(class, _)| *class)
        .collect();
    let mut rest: Vec<usize> = counts
        .iter()
        .filter(|(_, n)| **n < recipe.size)
        .map(|(class, _)| *class)
        .collect();
    rng.shuffle(&mut frequent);
    rng.shuffle(&mut rest);
    let candidates: Vec<usize> = frequent.into_iter().chain(rest).collect();
    for candidate in &candidates {
        recipe.overlay_class = *candidate;
        let (symbol, shape, latin, arabic) = categories_present(recipe);
        if symbol && shape && latin && arabic {
            return;
        }
    }
    // Repair, still before any rule is stated: if weaving
    // would erase the sole symbol/shape carrier, reassign a
    // letter/digit class glyph (letters are supplied by the
    // phrase) to the missing category. Deterministic; the
    // stated rules then describe the final recipe exactly.
    if let Some(first) = candidates.first() {
        recipe.overlay_class = *first;
    }
    for _ in 0..4 {
        let (symbol, shape, latin, arabic) = categories_present(recipe);
        if symbol && shape && latin && arabic {
            return;
        }
        let missing: &[char] = if !symbol {
            &SYMBOLS
        } else if !shape {
            &SHAPES
        } else if !latin {
            &LATIN
        } else {
            &ARABIC
        };
        let base = base_layer(recipe);
        let mut class_glyph: BTreeMap<usize, char> = BTreeMap::new();
        for row in &base {
            for (glyph, class) in row {
                class_glyph.entry(*class).or_insert(*glyph);
            }
        }
        // Try every donor class: keep a replacement only if
        // it strictly reduces the number of missing
        // categories (never trades one absence for another).
        let missing_before = [symbol, shape, latin, arabic]
            .iter()
            .filter(|present| !**present)
            .count();
        let replacement = *rng.choice(missing);
        let mut repaired = false;
        for donor in class_glyph.keys().copied().collect::<Vec<_>>() {
            if donor == recipe.overlay_class {
                continue;
            }
            let original = match glyph_slot(recipe, donor) {
                Some(slot) => {
                    let original = *slot;
                    *slot = replacement;
                    original
                }
                None => continue,
            };
            let (s2, h2, l2, a2) = categories_present(recipe);
            let missing_after = [s2, h2, l2, a2].iter().filter(|present| !**present).count();
            if missing_after < missing_before {
                repaired = true;
                break;
            }
            if let Some(slot) = glyph_slot(recipe, donor) {
                *slot = original;
            }
        }
        if !repaired {
            return;
        }
    }
}

// ---------- forced reconstruction (the certificate) ----------

/// `(a * b) mod m` without overflow for any `a`, `b` and
/// `m >= 1`: coefficients in a (forged or hand-written) recipe
/// are unbounded `usize`, and the plain product panicked in
/// debug / wrapped in release even for recipes
/// [`validate_recipe`] accepts (team4 safety fuzz 2026-12-24).
/// Reducing first is exact: `(a*b) mod m` depends only on
/// `a mod m` and `b mod m`, and the reduced product fits u128.
fn mul_mod(a: usize, b: usize, m: usize) -> usize {
    ((a % m) as u128 * (b % m) as u128 % m as u128) as usize
}

/// `(a + b) mod m` without overflow; see [`mul_mod`].
fn add_mod(a: usize, b: usize, m: usize) -> usize {
    ((a % m) as u128 + (b % m) as u128) as usize % m
}

/// Base layer: (glyph, class) per cell, a pure function of the
/// payload. This is the mechanism's constructive law.
///
/// Panics with the typed validation message on a malformed
/// recipe; external/forged recipes must go through
/// [`try_base_layer`] (or [`validate_recipe`] first).
pub fn base_layer(recipe: &Recipe) -> Vec<Vec<(char, usize)>> {
    try_base_layer(recipe).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`base_layer`]: a malformed recipe (empty/ragged
/// payload, empty palette/phrase, size outside `1..=MAX_SIZE`,
/// class count disagreeing with the payload, ...) is a typed
/// `Err`, never a panic. Huge-but-well-formed coefficients are
/// accepted and computed exactly via modular reduction.
pub fn try_base_layer(recipe: &Recipe) -> Result<Vec<Vec<(char, usize)>>, String> {
    validate_recipe(recipe)?;
    Ok(base_layer_validated(recipe))
}

/// [`base_layer`] body; caller must have validated the recipe.
fn base_layer_validated(recipe: &Recipe) -> Vec<Vec<(char, usize)>> {
    let n = recipe.size;
    let mut layer = vec![vec![('.', 0usize); n]; n];
    match &recipe.payload {
        Payload::Tiling {
            motif,
            glyphs,
            off_r,
            off_c,
            flip_alternate,
        } => {
            let (ph, pw) = (motif.len(), motif[0].len());
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    // u128: offsets are unbounded in a forged recipe.
                    let (tr, tc) = (
                        (r as u128 + *off_r as u128) / ph as u128,
                        (c as u128 + *off_c as u128) / pw as u128,
                    );
                    let mut mc = add_mod(c, *off_c, pw);
                    if *flip_alternate && (tr + tc) % 2 == 1 {
                        mc = pw - 1 - mc;
                    }
                    let class = motif[add_mod(r, *off_r, ph)][mc];
                    *cell = (glyphs[class], class);
                }
            }
        }
        Payload::Symmetry { glyphs, a, b, d } => {
            let k = glyphs.len();
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let (cr, cc) = canonical_orbit(r, c, n);
                    let class = add_mod(add_mod(mul_mod(*a, cr, k), mul_mod(*b, cc, k), k), *d, k);
                    *cell = (glyphs[class], class);
                }
            }
        }
        Payload::Path {
            bg_glyphs,
            bg_a,
            bg_b,
            threads,
        } => {
            let bg = bg_glyphs.len();
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let class = add_mod(mul_mod(*bg_a, r, bg), mul_mod(*bg_b, c, bg), bg);
                    *cell = (bg_glyphs[class], class);
                }
            }
            for (index, (sr, sc, steps, word)) in threads.iter().enumerate() {
                let letters: Vec<char> = word.chars().collect();
                let (mut r, mut c) = (*sr as i32, *sc as i32);
                fn place(
                    layer: &mut [Vec<(char, usize)>],
                    n: usize,
                    r: i32,
                    c: i32,
                    glyph: char,
                    class: usize,
                ) {
                    if r >= 0 && c >= 0 && (r as usize) < n && (c as usize) < n {
                        layer[r as usize][c as usize] = (glyph, class);
                    }
                }
                place(&mut layer, n, r, c, letters[0], bg + index);
                for (step, dir) in steps.chars().enumerate() {
                    match dir {
                        'E' => c += 1,
                        'W' => c -= 1,
                        'S' => r += 1,
                        _ => r -= 1,
                    }
                    place(
                        &mut layer,
                        n,
                        r,
                        c,
                        letters[(step + 1) % letters.len()],
                        bg + index,
                    );
                }
            }
        }
        Payload::Region { seeds } => {
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let mut best = 0usize;
                    let mut best_dist = u128::MAX;
                    for (index, (sr, sc, _)) in seeds.iter().enumerate() {
                        let dist = r.abs_diff(*sr) as u128 + c.abs_diff(*sc) as u128;
                        if dist < best_dist {
                            best_dist = dist;
                            best = index;
                        }
                    }
                    *cell = (seeds[best].2, best);
                }
            }
        }
        Payload::WordWeave {
            words,
            shift_a,
            shift_b,
            sep_glyphs,
            sep_every,
            sep_offset,
        } => {
            for (r, row) in layer.iter_mut().enumerate() {
                let letters: Vec<char> = words[r % words.len()].chars().collect();
                for (c, cell) in row.iter_mut().enumerate() {
                    let glyph = if add_mod(c, *sep_offset, *sep_every) == 0 {
                        sep_glyphs[(r + c) % sep_glyphs.len()]
                    } else {
                        letters[add_mod(
                            add_mod(c, mul_mod(*shift_a, r, letters.len()), letters.len()),
                            *shift_b,
                            letters.len(),
                        )]
                    };
                    let class = (glyph as usize + r) % recipe.classes;
                    *cell = (glyph, class);
                }
            }
        }
        Payload::Stamp {
            bitmap,
            spacing,
            off_r,
            off_c,
            glyph_on,
            glyph_off,
        } => {
            let side = bitmap.len();
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let (lr, lc) = (add_mod(r, *off_r, *spacing), add_mod(c, *off_c, *spacing));
                    let stamped = lr < side && lc < side && bitmap[lr].as_bytes()[lc] == b'#';
                    *cell = if stamped {
                        let parity = (((r as u128 + *off_r as u128) / *spacing as u128
                            + (c as u128 + *off_c as u128) / *spacing as u128)
                            % 2) as usize;
                        (glyph_on[parity], 2 + parity)
                    } else {
                        let parity = (r + c) % 2;
                        (glyph_off[parity], parity)
                    };
                }
            }
        }
        Payload::Arithmetic {
            glyphs,
            coeff,
            modulus,
        } => {
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let m = *modulus;
                    let class = [
                        mul_mod(mul_mod(coeff[0], r, m), r, m),
                        mul_mod(mul_mod(coeff[1], c, m), c, m),
                        mul_mod(mul_mod(coeff[2], r, m), c, m),
                        mul_mod(coeff[3], r, m),
                        mul_mod(coeff[4], c, m),
                        coeff[5] % m,
                    ]
                    .into_iter()
                    .fold(0usize, |acc, term| add_mod(acc, term, m));
                    *cell = (glyphs[class], class);
                }
            }
        }
        Payload::Nested { glyphs, twist } => {
            let k = glyphs.len();
            for (r, row) in layer.iter_mut().enumerate() {
                for (c, cell) in row.iter_mut().enumerate() {
                    let layer_index = r.min(c).min(n - 1 - r).min(n - 1 - c);
                    let mut class = layer_index % k;
                    if *twist > 0 && (r + c).is_multiple_of(*twist) {
                        class = (class + 1) % k;
                    }
                    *cell = (glyphs[class], class);
                }
            }
        }
    }
    layer
}

/// Canonical representative of a cell's dihedral orbit.
fn canonical_orbit(r: usize, c: usize, n: usize) -> (usize, usize) {
    let transforms = [
        (r, c),
        (r, n - 1 - c),
        (n - 1 - r, c),
        (n - 1 - r, n - 1 - c),
        (c, r),
        (c, n - 1 - r),
        (n - 1 - c, r),
        (n - 1 - c, n - 1 - r),
    ];
    *transforms.iter().min().unwrap()
}

/// Forced reconstruction: base layer, then phrase weave over
/// the overlay class in reading order, then the colour law.
/// Pure and deterministic; this function *is* the uniqueness
/// proof obligation discharged by construction.
///
/// Panics with the typed validation message on a malformed
/// recipe; external/forged recipes must go through
/// [`try_reconstruct`].
pub fn reconstruct(recipe: &Recipe) -> Vec<Vec<String>> {
    try_reconstruct(recipe).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`reconstruct`]: malformed recipe is a typed `Err`,
/// never a panic (see [`try_base_layer`]).
pub fn try_reconstruct(recipe: &Recipe) -> Result<Vec<Vec<String>>, String> {
    validate_recipe(recipe)?;
    Ok(reconstruct_validated(recipe))
}

/// [`reconstruct`] body; caller must have validated the recipe.
fn reconstruct_validated(recipe: &Recipe) -> Vec<Vec<String>> {
    let base = base_layer_validated(recipe);
    let letters: Vec<char> = recipe
        .phrase
        .chars()
        .filter(|ch| !ch.is_whitespace())
        .collect();
    let mut weave_index = 0usize;
    let palette_len = recipe.palette.len();
    base.iter()
        .enumerate()
        .map(|(r, row)| {
            row.iter()
                .enumerate()
                .map(|(c, (glyph, class))| {
                    let shown = if *class == recipe.overlay_class {
                        let letter = letters[weave_index % letters.len()];
                        weave_index += 1;
                        letter
                    } else {
                        *glyph
                    };
                    let colour = recipe.palette[add_mod(
                        add_mod(
                            mul_mod(recipe.colour_a, r, palette_len),
                            mul_mod(recipe.colour_b, c, palette_len),
                            palette_len,
                        ),
                        *class,
                        palette_len,
                    )];
                    format!("{colour}{shown}")
                })
                .collect()
        })
        .collect()
}

/// Does `grid` satisfy every stated rule of `recipe`? Cellwise
/// check against the forced reconstruction (audit helper; the
/// generation path never searches with it). A malformed recipe
/// satisfies nothing: `false`, never a panic.
pub fn satisfies(recipe: &Recipe, grid: &[Vec<String>]) -> bool {
    match try_reconstruct(recipe) {
        Ok(expected) => grid == expected.as_slice(),
        Err(_) => false,
    }
}

// ---------- independent certificate verification ----------
//
// The gate every `unique: true` in this module must pass.
// `satisfies` above is definitional (equality with
// `reconstruct`), so it can never catch a drift between the
// generator, the stated rules and the ideal. This section
// re-derives the grid with a second implementation, checks
// the stated rules actually carry every recipe essential,
// and checks cellwise singleton/mutation rejection under the
// decomposed recipe semantics. It is linear-ish in the grid
// (candidate universe x cells), never a search over grids.

/// Evidence produced by [`verify_core_certificate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertificateReport {
    /// Cells checked.
    pub cells_checked: usize,
    /// Cells admitting exactly one candidate token.
    pub singleton_cells: usize,
    /// Single-cell mutations checked and rejected.
    pub mutations_rejected: usize,
    /// `exhaustive` (size <= 16) or `sampled`.
    pub mutation_mode: &'static str,
    /// Recipe essentials found verbatim in the stated rules.
    pub essentials_checked: usize,
    /// Repeated reconstruction/rule-stating agreed exactly.
    pub deterministic: bool,
    /// The independent implementation rebuilt the same grid.
    pub independent_agrees: bool,
}

/// Number of classes the payload can actually produce.
fn class_bound(recipe: &Recipe) -> usize {
    match &recipe.payload {
        Payload::Tiling { glyphs, .. }
        | Payload::Symmetry { glyphs, .. }
        | Payload::Arithmetic { glyphs, .. }
        | Payload::Nested { glyphs, .. } => glyphs.len(),
        Payload::Path {
            bg_glyphs, threads, ..
        } => bg_glyphs.len() + threads.len(),
        Payload::Region { seeds } => seeds.len(),
        Payload::WordWeave { .. } => recipe.classes,
        Payload::Stamp { .. } => 4,
    }
}

/// Structural well-formedness of a recipe: everything
/// [`reconstruct`]/[`describe_recipe`] assume, checked loudly
/// instead of panicking or silently clipping. In particular a
/// thread leaving the grid is rejected, because the stated
/// rules do not describe clipping; an empty palette/phrase,
/// ragged motif/bitmap, zero modulus/separator period, or a
/// class count disagreeing with the payload are all refused.
pub fn validate_recipe(recipe: &Recipe) -> Result<(), String> {
    let bad = |what: &str| Err(format!("malformed recipe ({}): {what}", recipe.mechanism));
    if recipe.size == 0 || recipe.size > MAX_SIZE {
        return bad("size outside 1..=MAX_SIZE");
    }
    if recipe.palette.is_empty() {
        return bad("empty colour palette");
    }
    let mut seen_colours = HashSet::new();
    for colour in &recipe.palette {
        if !COLOUR_NAMES.iter().any(|(letter, _)| letter == colour) {
            return bad("palette letter is not a known colour");
        }
        if !seen_colours.insert(*colour) {
            return bad("duplicate palette letter");
        }
    }
    if !recipe.phrase.chars().any(|ch| !ch.is_whitespace()) {
        return bad("woven phrase has no letters");
    }
    let bound = class_bound(recipe);
    if bound == 0 || recipe.classes != bound {
        return bad("classes disagrees with payload class bound");
    }
    if recipe.overlay_class >= bound {
        return bad("overlay class outside payload classes");
    }
    match &recipe.payload {
        Payload::Tiling { motif, glyphs, .. } => {
            if glyphs.is_empty() || motif.is_empty() || motif[0].is_empty() {
                return bad("empty motif or glyph list");
            }
            if motif.iter().any(|row| row.len() != motif[0].len()) {
                return bad("ragged motif");
            }
            if motif.iter().flatten().any(|class| *class >= glyphs.len()) {
                return bad("motif class outside glyph list");
            }
        }
        Payload::Symmetry { glyphs, .. } | Payload::Nested { glyphs, .. } => {
            if glyphs.is_empty() {
                return bad("empty glyph list");
            }
        }
        Payload::Path {
            bg_glyphs, threads, ..
        } => {
            if bg_glyphs.is_empty() {
                return bad("empty background glyph list");
            }
            for (sr, sc, steps, word) in threads {
                if word.is_empty() || *sr >= recipe.size || *sc >= recipe.size {
                    return bad("thread word empty or start outside grid");
                }
                let (mut r, mut c) = (*sr as i32, *sc as i32);
                for step in steps.chars() {
                    match step {
                        'E' => c += 1,
                        'W' => c -= 1,
                        'S' => r += 1,
                        'N' => r -= 1,
                        _ => return bad("thread step outside E/S/W/N"),
                    }
                    if r < 0 || c < 0 || r as usize >= recipe.size || c as usize >= recipe.size {
                        return bad("thread leaves the grid (rules state no clipping)");
                    }
                }
            }
        }
        Payload::Region { seeds } => {
            if seeds.is_empty() {
                return bad("no region seeds");
            }
            let mut cells = HashSet::new();
            for (r, c, _) in seeds {
                if *r >= recipe.size || *c >= recipe.size || !cells.insert((*r, *c)) {
                    return bad("region seed outside grid or duplicated");
                }
            }
        }
        Payload::WordWeave {
            words,
            sep_glyphs,
            sep_every,
            ..
        } => {
            if words.is_empty() || words.iter().any(|word| word.is_empty()) {
                return bad("empty word list or word");
            }
            if sep_glyphs.is_empty() || *sep_every == 0 {
                return bad("empty separators or zero separator period");
            }
        }
        Payload::Stamp {
            bitmap, spacing, ..
        } => {
            if bitmap.is_empty() || bitmap[0].is_empty() || *spacing == 0 {
                return bad("empty bitmap or zero spacing");
            }
            if bitmap
                .iter()
                .any(|row| row.chars().count() != bitmap[0].chars().count())
            {
                return bad("ragged bitmap");
            }
            if bitmap
                .iter()
                .any(|row| row.chars().any(|ch| ch != '#' && ch != '.'))
            {
                return bad("bitmap outside #/. alphabet");
            }
        }
        Payload::Arithmetic {
            glyphs, modulus, ..
        } => {
            if glyphs.is_empty() || *modulus == 0 || *modulus > glyphs.len() {
                return bad("modulus outside 1..=glyph count");
            }
        }
    }
    Ok(())
}

/// Independent per-cell semantics: (class, base glyph) derived
/// by a second code path from [`base_layer`] — folded orbit
/// representative instead of enumerating 8 images, thread
/// coverage test instead of painting, `min_by_key` region
/// choice, Horner-form arithmetic. Assumes a validated recipe.
fn independent_class_glyph(recipe: &Recipe, r: usize, c: usize) -> (usize, char) {
    let n = recipe.size;
    match &recipe.payload {
        Payload::Tiling {
            motif,
            glyphs,
            off_r,
            off_c,
            flip_alternate,
        } => {
            let (ph, pw) = (motif.len(), motif[0].len());
            let tile_r = (r as u128 + *off_r as u128) / ph as u128;
            let tile_c = (c as u128 + *off_c as u128) / pw as u128;
            let mut mc = add_mod(c, *off_c, pw);
            if *flip_alternate && (tile_r + tile_c) % 2 == 1 {
                mc = pw - 1 - mc;
            }
            let class = motif[add_mod(r, *off_r, ph)][mc];
            (class, glyphs[class])
        }
        Payload::Symmetry { glyphs, a, b, d } => {
            // Lexicographically smallest dihedral image equals
            // the folded representative (checked exhaustively
            // in tests against `canonical_orbit`).
            let fr = r.min(n - 1 - r);
            let fc = c.min(n - 1 - c);
            let (cr, cc) = (fr.min(fc), fr.max(fc));
            let k = glyphs.len();
            let class = add_mod(add_mod(mul_mod(*a, cr, k), mul_mod(*b, cc, k), k), *d, k);
            (class, glyphs[class])
        }
        Payload::Path {
            bg_glyphs,
            bg_a,
            bg_b,
            threads,
        } => {
            let bg = bg_glyphs.len();
            let mut class = add_mod(mul_mod(*bg_a, r, bg), mul_mod(*bg_b, c, bg), bg);
            let mut glyph = bg_glyphs[class];
            for (index, (sr, sc, steps, word)) in threads.iter().enumerate() {
                let letters: Vec<char> = word.chars().collect();
                let (mut tr, mut tc) = (*sr as i32, *sc as i32);
                let mut position = 0usize;
                loop {
                    if tr == r as i32 && tc == c as i32 {
                        class = bg + index;
                        glyph = letters[position % letters.len()];
                    }
                    if position >= steps.chars().count() {
                        break;
                    }
                    match steps.chars().nth(position).unwrap() {
                        'E' => tc += 1,
                        'W' => tc -= 1,
                        'S' => tr += 1,
                        _ => tr -= 1,
                    }
                    position += 1;
                }
            }
            (class, glyph)
        }
        Payload::Region { seeds } => {
            let (index, (_, _, glyph)) = seeds
                .iter()
                .enumerate()
                .min_by_key(|(index, (sr, sc, _))| {
                    (r.abs_diff(*sr) as u128 + c.abs_diff(*sc) as u128, *index)
                })
                .unwrap();
            (index, *glyph)
        }
        Payload::WordWeave {
            words,
            shift_a,
            shift_b,
            sep_glyphs,
            sep_every,
            sep_offset,
        } => {
            let glyph = if add_mod(c, *sep_offset, *sep_every) == 0 {
                sep_glyphs[(r + c) % sep_glyphs.len()]
            } else {
                let letters: Vec<char> = words[r % words.len()].chars().collect();
                letters[add_mod(
                    add_mod(c, mul_mod(*shift_a, r, letters.len()), letters.len()),
                    *shift_b,
                    letters.len(),
                )]
            };
            ((glyph as usize + r) % recipe.classes, glyph)
        }
        Payload::Stamp {
            bitmap,
            spacing,
            off_r,
            off_c,
            glyph_on,
            glyph_off,
        } => {
            let side = bitmap.len();
            let (lr, lc) = (add_mod(r, *off_r, *spacing), add_mod(c, *off_c, *spacing));
            let stamped = lr < side
                && lc < bitmap[lr].chars().count()
                && bitmap[lr].chars().nth(lc) == Some('#');
            if stamped {
                let parity = (((r as u128 + *off_r as u128) / *spacing as u128
                    + (c as u128 + *off_c as u128) / *spacing as u128)
                    % 2) as usize;
                (2 + parity, glyph_on[parity])
            } else {
                let parity = (r + c) % 2;
                (parity, glyph_off[parity])
            }
        }
        Payload::Arithmetic {
            glyphs,
            coeff,
            modulus,
        } => {
            // Horner form, each step reduced mod m (exact, no overflow).
            let m = *modulus;
            let class = add_mod(
                add_mod(
                    mul_mod(
                        add_mod(
                            add_mod(mul_mod(coeff[0], r, m), mul_mod(coeff[2], c, m), m),
                            coeff[3],
                            m,
                        ),
                        r,
                        m,
                    ),
                    mul_mod(add_mod(mul_mod(coeff[1], c, m), coeff[4], m), c, m),
                    m,
                ),
                coeff[5],
                m,
            );
            (class, glyphs[class])
        }
        Payload::Nested { glyphs, twist } => {
            let layer = [r, c, n - 1 - r, n - 1 - c].into_iter().min().unwrap();
            let mut class = layer % glyphs.len();
            if *twist > 0 && (r + c).is_multiple_of(*twist) {
                class = (class + 1) % glyphs.len();
            }
            (class, glyphs[class])
        }
    }
}

/// Independent reconstruction: class grid first, weave rank by
/// overlay prefix counts (not a streaming counter), then the
/// colour law. Must agree with [`reconstruct`] cell for cell.
pub fn independent_grid(recipe: &Recipe) -> Result<Vec<Vec<String>>, String> {
    validate_recipe(recipe)?;
    let n = recipe.size;
    let classes: Vec<Vec<(usize, char)>> = (0..n)
        .map(|r| {
            (0..n)
                .map(|c| independent_class_glyph(recipe, r, c))
                .collect()
        })
        .collect();
    let letters: Vec<char> = recipe
        .phrase
        .chars()
        .filter(|ch| !ch.is_whitespace())
        .collect();
    let mut rows_before = vec![0usize; n];
    for r in 1..n {
        rows_before[r] = rows_before[r - 1]
            + classes[r - 1]
                .iter()
                .filter(|(class, _)| *class == recipe.overlay_class)
                .count();
    }
    Ok((0..n)
        .map(|r| {
            let mut before_in_row = 0usize;
            (0..n)
                .map(|c| {
                    let (class, base_glyph) = classes[r][c];
                    let glyph = if class == recipe.overlay_class {
                        let letter = letters[(rows_before[r] + before_in_row) % letters.len()];
                        before_in_row += 1;
                        letter
                    } else {
                        base_glyph
                    };
                    let palette_len = recipe.palette.len();
                    let colour = recipe.palette[add_mod(
                        add_mod(
                            mul_mod(recipe.colour_a, r, palette_len),
                            mul_mod(recipe.colour_b, c, palette_len),
                            palette_len,
                        ),
                        class,
                        palette_len,
                    )];
                    format!("{colour}{glyph}")
                })
                .collect()
        })
        .collect())
}

/// Every substring the stated rules must contain for the
/// prompt to determine the recipe: mechanism parameters,
/// glyph assignments, phrase, overlay class, colour law and
/// palette order. Derived from the recipe alone, so a
/// `describe_recipe` drift that drops a parameter is caught.
fn recipe_essentials(recipe: &Recipe) -> Vec<String> {
    let n = recipe.size;
    let glyph_entries = |glyphs: &[char]| -> Vec<String> {
        glyphs
            .iter()
            .enumerate()
            .map(|(i, g)| format!("class {i} = {g}"))
            .collect()
    };
    let mut essentials = vec![
        format!("Grid {n}x{n}"),
        "WEAVE LAW".to_string(),
        format!("cells whose class is {}", recipe.overlay_class),
        format!("{:?}", recipe.phrase),
        "COLOUR LAW".to_string(),
        format!(
            "palette[({}*r + {}*c + class) mod {}]",
            recipe.colour_a,
            recipe.colour_b,
            recipe.palette.len()
        ),
        format!(
            "[{}]",
            recipe
                .palette
                .iter()
                .map(|letter| {
                    let name = COLOUR_NAMES
                        .iter()
                        .find(|(c, _)| c == letter)
                        .map(|(_, name)| *name)
                        .unwrap_or("?");
                    format!("{letter}={name}")
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
    ];
    match &recipe.payload {
        Payload::Tiling {
            motif,
            glyphs,
            off_r,
            off_c,
            flip_alternate,
        } => {
            essentials.push("MECHANISM tiling-motif".into());
            essentials.push(format!(
                "[{}]",
                motif
                    .iter()
                    .map(|row| row
                        .iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join(" "))
                    .collect::<Vec<_>>()
                    .join(" / ")
            ));
            essentials.push(format!("(r+{off_r}) mod {}", motif.len()));
            essentials.push(format!("(c+{off_c}) mod {}", motif[0].len()));
            if *flip_alternate {
                essentials.push("mirrored horizontally".into());
                essentials.push(format!("tile row = (r+{off_r}) div {}", motif.len()));
                essentials.push(format!("tile column = (c+{off_c}) div {}", motif[0].len()));
            }
            essentials.extend(glyph_entries(glyphs));
        }
        Payload::Symmetry { glyphs, a, b, d } => {
            essentials.push("MECHANISM symmetry-orbit".into());
            essentials.push("lexicographically smallest".into());
            essentials.push(format!(
                "Class = ({a}*cr + {b}*cc + {d}) mod {}",
                glyphs.len()
            ));
            essentials.extend(glyph_entries(glyphs));
        }
        Payload::Path {
            bg_glyphs,
            bg_a,
            bg_b,
            threads,
        } => {
            essentials.push("MECHANISM path/thread".into());
            essentials.push(format!(
                "class = ({bg_a}*r + {bg_b}*c) mod {}",
                bg_glyphs.len()
            ));
            essentials.extend(glyph_entries(bg_glyphs));
            for (index, (sr, sc, steps, word)) in threads.iter().enumerate() {
                essentials.push(format!("(class {})", bg_glyphs.len() + index));
                essentials.push(format!("starts at row {sr}, column {sc}"));
                essentials.push(format!("steps {steps}"));
                essentials.push(format!("word {word:?}"));
            }
            essentials.push("Later threads overwrite earlier ones".into());
        }
        Payload::Region { seeds } => {
            essentials.push("MECHANISM region-partition".into());
            essentials.push("Manhattan distance".into());
            essentials.push("ties go to the lowest region index".into());
            for (i, (r, c, g)) in seeds.iter().enumerate() {
                essentials.push(format!("region {i} seed (row {r}, col {c}) glyph {g}"));
            }
        }
        Payload::WordWeave {
            words,
            shift_a,
            shift_b,
            sep_glyphs,
            sep_every,
            sep_offset,
        } => {
            essentials.push("MECHANISM word-weave".into());
            for word in words {
                essentials.push(format!("{word:?}"));
            }
            essentials.push(format!("({shift_a}*r + {shift_b})"));
            essentials.push(format!("(c + {sep_offset}) mod {sep_every} = 0"));
            essentials.push(format!(
                "[{}]",
                sep_glyphs
                    .iter()
                    .map(|g| g.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
            essentials.push(format!(
                "Class = (Unicode code point of the shown glyph + r) mod {}",
                recipe.classes
            ));
        }
        Payload::Stamp {
            bitmap,
            spacing,
            off_r,
            off_c,
            glyph_on,
            glyph_off,
        } => {
            essentials.push("MECHANISM glyph-shape stamp".into());
            essentials.push(format!("[{}]", bitmap.join(" / ")));
            essentials.push(format!("spacing {spacing}"));
            essentials.push(format!(
                "((r+{off_r}) mod {spacing}, (c+{off_c}) mod {spacing})"
            ));
            essentials.push(format!("class 2 = {}", glyph_on[0]));
            essentials.push(format!("class 3 = {}", glyph_on[1]));
            essentials.push(format!("class 0 = {}", glyph_off[0]));
            essentials.push(format!("class 1 = {}", glyph_off[1]));
        }
        Payload::Arithmetic {
            glyphs,
            coeff,
            modulus,
        } => {
            essentials.push("MECHANISM arithmetic-progression lattice".into());
            essentials.push(format!(
                "class = ({}*r^2 + {}*c^2 + {}*r*c + {}*r + {}*c + {}) mod {modulus}",
                coeff[0], coeff[1], coeff[2], coeff[3], coeff[4], coeff[5]
            ));
            essentials.extend(glyph_entries(glyphs));
        }
        Payload::Nested { glyphs, twist } => {
            essentials.push("MECHANISM nested-frame".into());
            essentials.push(format!("min(r, c, {n}-1-r, {n}-1-c)"));
            essentials.push(format!("Class = layer mod {}", glyphs.len()));
            if *twist > 0 {
                essentials.push(format!("(r+c) mod {twist} = 0"));
            }
            essentials.extend(glyph_entries(glyphs));
        }
    }
    essentials
}

/// Verify a core task's uniqueness certificate independently
/// of the generation path. This is the only route to
/// `unique: true` in this module: build, mounts and the
/// extension face all call it (directly or via the core) and
/// refuse loudly on failure.
///
/// Checks, in order: recipe well-formedness; grid shape and
/// token form; deterministic reconstruction and rule-stating
/// (repeated calls identical, rules equal the stated recipe);
/// independent reconstruction agrees with the ideal; every
/// recipe essential stated verbatim in the rules and no
/// placeholder leakage; every cell singleton over the full
/// candidate universe (all colour letters x all glyphs in
/// play plus an outsider) under the decomposed colour/glyph
/// laws; single-cell mutations (colour flip, glyph flip,
/// both) rejected, exhaustive at size <= 16 and
/// deterministically sampled above.
pub fn verify_core_certificate(core: &CoreTask) -> Result<CertificateReport, String> {
    let recipe = &core.recipe;
    validate_recipe(recipe)?;
    let n = recipe.size;
    if core.grid.len() != n || core.grid.iter().any(|row| row.len() != n) {
        return Err("certificate: ideal grid shape disagrees with recipe size".into());
    }
    if core
        .grid
        .iter()
        .flatten()
        .any(|token| token.chars().count() != 2)
    {
        return Err("certificate: ideal token is not colour letter + glyph".into());
    }
    // Determinism + reconstruction agreement.
    let rebuilt_a = reconstruct(recipe);
    let rebuilt_b = reconstruct(recipe);
    let rules_a = describe_recipe(recipe);
    let rules_b = describe_recipe(recipe);
    if rebuilt_a != rebuilt_b || rules_a != rules_b {
        return Err("certificate: reconstruction/rule-stating is not deterministic".into());
    }
    if rebuilt_a != core.grid {
        return Err("certificate: ideal grid is not reconstruct(recipe)".into());
    }
    if rules_a != core.rules {
        return Err("certificate: stated rules are not describe_recipe(recipe)".into());
    }
    let independent_a = independent_grid(recipe)?;
    let independent_b = independent_grid(recipe)?;
    if independent_a != independent_b {
        return Err("certificate: independent reconstruction is not deterministic".into());
    }
    if independent_a != core.grid {
        return Err("certificate: independent implementation disagrees with ideal grid".into());
    }
    // Prompt completeness: essentials stated, no placeholders.
    let rules_text = core.rules.join("\n");
    for placeholder in ["off_r", "off_c", "{", "}", "TODO"] {
        if rules_text.contains(placeholder) {
            return Err(format!(
                "certificate: stated rules leak placeholder {placeholder:?}"
            ));
        }
    }
    let essentials = recipe_essentials(recipe);
    for essential in &essentials {
        if !rules_text.contains(essential.as_str()) {
            return Err(format!(
                "certificate: stated rules omit recipe essential {essential:?}"
            ));
        }
    }
    // Cellwise singleton over the candidate universe, under
    // the decomposed laws: colour must equal the colour law,
    // glyph must equal the mechanism/weave glyph law. The
    // expected components come from the independent grid.
    let mut glyph_universe: Vec<char> = Vec::new();
    for token in core.grid.iter().flatten() {
        if let Some(glyph) = token.chars().nth(1) {
            if !glyph_universe.contains(&glyph) {
                glyph_universe.push(glyph);
            }
        }
    }
    for outsider in ['+', '▲', 'A', 'ب', '0'] {
        if !glyph_universe.contains(&outsider) {
            glyph_universe.push(outsider);
            break;
        }
    }
    let expected: Vec<Vec<(char, char)>> = independent_a
        .iter()
        .map(|row| {
            row.iter()
                .map(|token| {
                    let mut chars = token.chars();
                    (chars.next().unwrap(), chars.next().unwrap())
                })
                .collect()
        })
        .collect();
    let mut singleton_cells = 0usize;
    for (r, row) in expected.iter().enumerate().take(n) {
        for (c, (want_colour, want_glyph)) in row.iter().enumerate().take(n) {
            let (want_colour, want_glyph) = (*want_colour, *want_glyph);
            let admitted = COLOUR_NAMES
                .iter()
                .flat_map(|(colour, _)| glyph_universe.iter().map(move |glyph| (*colour, *glyph)))
                .filter(|(colour, glyph)| *colour == want_colour && *glyph == want_glyph)
                .count();
            if admitted != 1 {
                return Err(format!(
                    "certificate: cell ({r},{c}) admits {admitted} candidate tokens, not exactly one"
                ));
            }
            singleton_cells += 1;
        }
    }
    // Mutation rejection: a mutated grid is admitted iff every
    // cell token matches the decomposed laws; check with an
    // override instead of cloning the grid.
    let admitted_with = |override_cell: (usize, usize), override_token: &str| -> bool {
        (0..n).all(|r| {
            (0..n).all(|c| {
                let token = if (r, c) == override_cell {
                    override_token
                } else {
                    core.grid[r][c].as_str()
                };
                let mut chars = token.chars();
                match (chars.next(), chars.next(), chars.next()) {
                    (Some(colour), Some(glyph), None) => (colour, glyph) == expected[r][c],
                    _ => false,
                }
            })
        })
    };
    let exhaustive = n <= 16;
    let mut sampled: Vec<(usize, usize)> = Vec::new();
    if exhaustive {
        for r in 0..n {
            for c in 0..n {
                sampled.push((r, c));
            }
        }
    } else {
        let push = |cell: (usize, usize), sampled: &mut Vec<(usize, usize)>| {
            if !sampled.contains(&cell) {
                sampled.push(cell);
            }
        };
        for cell in [
            (0, 0),
            (0, n - 1),
            (n - 1, 0),
            (n - 1, n - 1),
            (n / 2, n / 2),
            (0, n / 2),
            (n / 2, 0),
            (n - 1, n / 2),
            (n / 2, n - 1),
        ] {
            push(cell, &mut sampled);
        }
        // First/last overlay (weave) cells: the interlock seam.
        let overlay_cells: Vec<(usize, usize)> = (0..n)
            .flat_map(|r| (0..n).map(move |c| (r, c)))
            .filter(|(r, c)| independent_class_glyph(recipe, *r, *c).0 == recipe.overlay_class)
            .collect();
        if let (Some(first), Some(last)) = (overlay_cells.first(), overlay_cells.last()) {
            push(*first, &mut sampled);
            push(*last, &mut sampled);
        }
        let stride = (n * n).div_ceil(64).max(1);
        let mut index = 0usize;
        while index < n * n {
            push((index / n, index % n), &mut sampled);
            index += stride;
        }
    }
    let mut mutations_rejected = 0usize;
    for (r, c) in &sampled {
        let (colour, glyph) = expected[*r][*c];
        let other_colour = COLOUR_NAMES
            .iter()
            .map(|(letter, _)| *letter)
            .find(|letter| *letter != colour)
            .unwrap();
        let other_glyph = glyph_universe
            .iter()
            .copied()
            .find(|candidate| *candidate != glyph)
            .unwrap();
        for mutated in [
            format!("{other_colour}{glyph}"),
            format!("{colour}{other_glyph}"),
            format!("{other_colour}{other_glyph}"),
        ] {
            if admitted_with((*r, *c), &mutated) {
                return Err(format!(
                    "certificate: single-cell mutation {mutated:?} at ({r},{c}) is still admitted"
                ));
            }
            mutations_rejected += 1;
        }
    }
    Ok(CertificateReport {
        cells_checked: n * n,
        singleton_cells,
        mutations_rejected,
        mutation_mode: if exhaustive { "exhaustive" } else { "sampled" },
        essentials_checked: essentials.len(),
        deterministic: true,
        independent_agrees: true,
    })
}

/// Canonical fingerprint of an ideal grid: minimum, over the
/// 8 dihedral transforms, of the first-occurrence relabelling
/// of colours and glyphs separately. Two grids that differ
/// only by renaming colours/glyphs or by rotation/reflection
/// share a fingerprint, so canonical distinctness is a
/// stricter anti-stereotypy measure than raw distinctness.
pub fn canonical_grid_fingerprint(ideal: &str) -> String {
    let rows: Vec<Vec<&str>> = ideal
        .lines()
        .map(|line| line.split_whitespace().collect())
        .filter(|row: &Vec<&str>| !row.is_empty())
        .collect();
    if rows.is_empty() || rows.iter().any(|row| row.len() != rows[0].len()) {
        return String::new();
    }
    let (height, width) = (rows.len(), rows[0].len());
    let mut best: Option<String> = None;
    for transform in 0..8 {
        let (out_h, out_w) = if transform < 4 {
            (height, width)
        } else {
            (width, height)
        };
        let mut colour_ranks: BTreeMap<char, usize> = BTreeMap::new();
        let mut glyph_ranks: BTreeMap<char, usize> = BTreeMap::new();
        let mut encoded = String::new();
        for or in 0..out_h {
            for oc in 0..out_w {
                let (r, c) = match transform {
                    0 => (or, oc),
                    1 => (or, width - 1 - oc),
                    2 => (height - 1 - or, oc),
                    3 => (height - 1 - or, width - 1 - oc),
                    4 => (oc, or),
                    5 => (height - 1 - oc, or),
                    6 => (oc, width - 1 - or),
                    _ => (height - 1 - oc, width - 1 - or),
                };
                let mut chars = rows[r][c].chars();
                let colour = chars.next().unwrap_or('?');
                let glyph = chars.next().unwrap_or('?');
                let next = colour_ranks.len();
                let colour_rank = *colour_ranks.entry(colour).or_insert(next);
                let next = glyph_ranks.len();
                let glyph_rank = *glyph_ranks.entry(glyph).or_insert(next);
                encoded.push_str(&format!("{colour_rank}.{glyph_rank};"));
            }
            encoded.push('/');
        }
        if best.as_ref().is_none_or(|current| encoded < *current) {
            best = Some(encoded);
        }
    }
    best.unwrap_or_default()
}

// ---------- stating the recipe as rules ----------

fn glyph_list(glyphs: &[char]) -> String {
    glyphs
        .iter()
        .enumerate()
        .map(|(i, g)| format!("class {i} = {g}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The numbered rules stating the full recipe: mechanism law,
/// weave law and colour law interlocked. A solver given only
/// these rules can reconstruct exactly one grid.
/// Stated rules for `recipe`. Panics with the typed validation
/// message on a malformed recipe; external/forged recipes must
/// go through [`try_describe_recipe`].
pub fn describe_recipe(recipe: &Recipe) -> Vec<String> {
    try_describe_recipe(recipe).unwrap_or_else(|e| panic!("{e}"))
}

/// Checked [`describe_recipe`]: malformed recipe is a typed
/// `Err`, never a panic (see [`try_base_layer`]).
pub fn try_describe_recipe(recipe: &Recipe) -> Result<Vec<String>, String> {
    validate_recipe(recipe)?;
    Ok(describe_recipe_validated(recipe))
}

/// [`describe_recipe`] body; caller must have validated.
fn describe_recipe_validated(recipe: &Recipe) -> Vec<String> {
    let n = recipe.size;
    let mut rules = vec![format!(
        "Grid {n}x{n}; rows and columns count from 0. Every cell holds one token: colour letter + glyph. First compute each cell's class and base glyph by the mechanism law, then apply the weave law, then the colour law. Exactly one grid satisfies all laws together."
    )];
    match &recipe.payload {
        Payload::Tiling {
            motif,
            glyphs,
            off_r,
            off_c,
            flip_alternate,
        } => {
            let rows: Vec<String> = motif
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                })
                .collect();
            let flip_text = if *flip_alternate {
                format!(", mirrored horizontally (column x becomes {}-x) whenever tile row + tile column is odd, tile row = (r+{off_r}) div {}, tile column = (c+{off_c}) div {}", motif[0].len() - 1, motif.len(), motif[0].len())
            } else {
                String::new()
            };
            rules.push(format!(
                "MECHANISM tiling-motif: motif of classes ({} rows x {} cols): [{}]. Cell (r,c) takes motif row (r+{off_r}) mod {}, motif column (c+{off_c}) mod {}{}. Base glyphs: {}.",
                motif.len(),
                motif[0].len(),
                rows.join(" / "),
                motif.len(),
                motif[0].len(),
                flip_text,
                glyph_list(glyphs)
            ));
        }
        Payload::Symmetry { glyphs, a, b, d } => {
            rules.push(format!(
                "MECHANISM symmetry-orbit: the orbit of (r,c) is its 8 dihedral images (rotations/reflections of the square); the canonical representative (cr,cc) is the lexicographically smallest image. Class = ({a}*cr + {b}*cc + {d}) mod {}. Base glyphs: {}.",
                glyphs.len(),
                glyph_list(glyphs)
            ));
        }
        Payload::Path {
            bg_glyphs,
            bg_a,
            bg_b,
            threads,
        } => {
            rules.push(format!(
                "MECHANISM path/thread background: class = ({bg_a}*r + {bg_b}*c) mod {}; base glyphs: {}.",
                bg_glyphs.len(),
                glyph_list(bg_glyphs)
            ));
            for (index, (sr, sc, steps, word)) in threads.iter().enumerate() {
                rules.push(format!(
                    "Thread {} (class {}): starts at row {sr}, column {sc}; steps {steps} (E=right, W=left, S=down, N=up), one cell per step including the start; its cells spell the word {word:?} cyclically in step order and overwrite the background. Later threads overwrite earlier ones where they cross.",
                    index + 1,
                    bg_glyphs.len() + index
                ));
            }
        }
        Payload::Region { seeds } => {
            let list: Vec<String> = seeds
                .iter()
                .enumerate()
                .map(|(i, (r, c, g))| format!("region {i} seed (row {r}, col {c}) glyph {g}"))
                .collect();
            rules.push(format!(
                "MECHANISM region-partition: {}. Each cell belongs to the region whose seed is nearest in Manhattan distance; ties go to the lowest region index. Class = region index, base glyph = region glyph.",
                list.join("; ")
            ));
        }
        Payload::WordWeave {
            words,
            shift_a,
            shift_b,
            sep_glyphs,
            sep_every,
            sep_offset,
        } => {
            rules.push(format!(
                "MECHANISM word-weave: row r spells word {} cyclically left to right (letters in stored order), starting at letter index ({shift_a}*r + {shift_b}) mod word length, so cell (r,c) shows word[(c + {shift_a}*r + {shift_b}) mod len], except separator columns where (c + {sep_offset}) mod {sep_every} = 0, which show separator glyphs [{}] cycling by (r+c) mod {}. Class = (Unicode code point of the shown glyph + r) mod {}.",
                words
                    .iter()
                    .map(|w| format!("{w:?}"))
                    .collect::<Vec<_>>()
                    .join(", then "),
                sep_glyphs
                    .iter()
                    .map(|g| g.to_string())
                    .collect::<Vec<_>>()
                    .join(" "),
                sep_glyphs.len(),
                recipe.classes
            ));
        }
        Payload::Stamp {
            bitmap,
            spacing,
            off_r,
            off_c,
            glyph_on,
            glyph_off,
        } => {
            rules.push(format!(
                "MECHANISM glyph-shape stamp: shape bitmap [{}] (# = stamped). Stamps sit on a lattice of spacing {spacing}: cell (r,c) is stamped iff ((r+{off_r}) mod {spacing}, (c+{off_c}) mod {spacing}) lies inside the bitmap on a #. Stamped class = 2 + parity of (stamp row + stamp column), stamp row = (r+{off_r}) div {spacing}, stamp column = (c+{off_c}) div {spacing}; stamped glyphs: class 2 = {}, class 3 = {}. Unstamped class = (r+c) mod 2; unstamped glyphs: class 0 = {}, class 1 = {}.",
                bitmap.join(" / "),
                glyph_on[0],
                glyph_on[1],
                glyph_off[0],
                glyph_off[1]
            ));
        }
        Payload::Arithmetic {
            glyphs,
            coeff,
            modulus,
        } => {
            rules.push(format!(
                "MECHANISM arithmetic-progression lattice: class = ({}*r^2 + {}*c^2 + {}*r*c + {}*r + {}*c + {}) mod {modulus}. Base glyphs: {}.",
                coeff[0],
                coeff[1],
                coeff[2],
                coeff[3],
                coeff[4],
                coeff[5],
                glyph_list(glyphs)
            ));
        }
        Payload::Nested { glyphs, twist } => {
            rules.push(format!(
                "MECHANISM nested-frame: frame layer of (r,c) is min(r, c, {n}-1-r, {n}-1-c). Class = layer mod {}{}. Base glyphs: {}.",
                glyphs.len(),
                if *twist > 0 {
                    format!(", then +1 mod {} whenever (r+c) mod {twist} = 0", glyphs.len())
                } else {
                    String::new()
                },
                glyph_list(glyphs)
            ));
        }
    }
    rules.push(format!(
        "WEAVE LAW (interlocked text): cells whose class is {} do not show their base glyph; in reading order (row by row, left to right) they spell the phrase {:?} cyclically, skipping spaces, one letter per such cell. Arabic letters are in stored order.",
        recipe.overlay_class, recipe.phrase
    ));
    let palette: Vec<String> = recipe
        .palette
        .iter()
        .map(|letter| {
            let name = COLOUR_NAMES
                .iter()
                .find(|(c, _)| c == letter)
                .map(|(_, name)| *name)
                .unwrap_or("?");
            format!("{letter}={name}")
        })
        .collect();
    rules.push(format!(
        "COLOUR LAW (interlocked): colour letter = palette[({}*r + {}*c + class) mod {}], palette = [{}] in this order. The class is the mechanism class before weaving, so colour depends on the mechanism, the position and the weave together.",
        recipe.colour_a,
        recipe.colour_b,
        recipe.palette.len(),
        palette.join(", ")
    ));
    rules
}

// ---------- the eight mechanism families ----------

/// Tiling-motif mechanism.
pub struct TilingMotif;
/// Symmetry-orbit mechanism.
pub struct SymmetryOrbit;
/// Path/thread mechanism.
pub struct PathThread;
/// Region-partition mechanism.
pub struct RegionPartition;
/// Word-weave mechanism.
pub struct WordWeave;
/// Glyph-shape stamp mechanism.
pub struct GlyphStamp;
/// Arithmetic-progression lattice mechanism.
pub struct ArithmeticLattice;
/// Nested-frame mechanism.
pub struct NestedFrame;

impl Mechanism for TilingMotif {
    fn id(&self) -> &'static str {
        "tiling-motif"
    }
    fn description(&self) -> &'static str {
        "a seed-drawn class motif tiles the grid, optionally mirror-flipped on alternate tiles"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["motif dimensions and entries are stated verbatim"]
    }
    fn min_size(&self) -> usize {
        6
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let classes = classes_for(spec.level);
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        let ph = 2 + rng.randbelow(3) as usize;
        let pw = 2 + rng.randbelow(3) as usize;
        let mut flat: Vec<usize> = (0..classes).collect();
        rng.shuffle(&mut flat);
        while flat.len() < ph * pw {
            flat.push(rng.randbelow(classes as u64) as usize);
        }
        flat.truncate(ph * pw);
        rng.shuffle(&mut flat);
        let motif: Vec<Vec<usize>> = flat.chunks(pw).map(|row| row.to_vec()).collect();
        recipe.payload = Payload::Tiling {
            motif,
            glyphs: pick_glyphs(&mut rng, classes),
            off_r: rng.randbelow(ph as u64) as usize,
            off_c: rng.randbelow(pw as u64) as usize,
            flip_alternate: rng.randbelow(2) == 0,
        };
        Ok(recipe)
    }
}

impl Mechanism for SymmetryOrbit {
    fn id(&self) -> &'static str {
        "symmetry-orbit"
    }
    fn description(&self) -> &'static str {
        "dihedral symmetry orbits share a class given by an arithmetic function of the canonical representative"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["orbit representative is the lexicographic minimum of the 8 dihedral images"]
    }
    fn min_size(&self) -> usize {
        7
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let classes = classes_for(spec.level);
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        let mut a = 1 + rng.randbelow(4) as usize;
        let b = 1 + rng.randbelow(4) as usize;
        if classes.is_multiple_of(2) && a.is_multiple_of(2) && b.is_multiple_of(2) {
            a += 1;
        }
        recipe.payload = Payload::Symmetry {
            glyphs: pick_glyphs(&mut rng, classes),
            a,
            b,
            d: rng.randbelow(classes as u64) as usize,
        };
        Ok(recipe)
    }
}

impl Mechanism for PathThread {
    fn id(&self) -> &'static str {
        "path-thread"
    }
    fn description(&self) -> &'static str {
        "monotone threads spelling words cross an arithmetic background"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &[
            "thread steps are stated verbatim; later threads overwrite earlier ones",
            "threads stay inside the grid by construction",
        ]
    }
    fn min_size(&self) -> usize {
        7
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let bg_classes = (2 + spec.level / 4).min(5);
        let thread_count = (1 + spec.level / 5).min(4);
        let classes = bg_classes + thread_count;
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        let n = spec.size;
        let mut threads = Vec::new();
        for _ in 0..thread_count {
            // Monotone thread: random interleaving of the exact
            // row/column displacements, so it lands in-grid by
            // construction (no search, no rejection loop).
            let sr = rng.randbelow((n / 3 + 1) as u64) as usize;
            let sc = rng.randbelow((n / 3 + 1) as u64) as usize;
            let dr = n - 1 - sr - rng.randbelow((n / 4 + 1) as u64) as usize;
            let dc = n - 1 - sc - rng.randbelow((n / 4 + 1) as u64) as usize;
            let mut steps: Vec<char> = std::iter::repeat_n('S', dr)
                .chain(std::iter::repeat_n('E', dc))
                .collect();
            rng.shuffle(&mut steps);
            let word = if rng.randbelow(2) == 0 {
                rng.choice(&LATIN_WORDS).to_string()
            } else {
                rng.choice(&ARABIC_WORDS).to_string()
            };
            threads.push((sr, sc, steps.into_iter().collect(), word));
        }
        recipe.payload = Payload::Path {
            bg_glyphs: pick_glyphs(&mut rng, bg_classes),
            bg_a: 1 + rng.randbelow(3) as usize,
            bg_b: 1 + rng.randbelow(3) as usize,
            threads,
        };
        Ok(recipe)
    }
}

impl Mechanism for RegionPartition {
    fn id(&self) -> &'static str {
        "region-partition"
    }
    fn description(&self) -> &'static str {
        "Voronoi regions around seed-drawn seed cells partition the grid"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["Manhattan distance; ties go to the lowest region index"]
    }
    fn min_size(&self) -> usize {
        7
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let regions = (3 + spec.level / 3).min(8);
        if regions > spec.size * spec.size {
            return Err(format!(
                "region-partition infeasible: {regions} regions exceed {} cells",
                spec.size * spec.size
            ));
        }
        let (mut rng, mut recipe) = common(seed, spec, self.id(), regions);
        let glyphs = pick_glyphs(&mut rng, regions);
        let mut cells: Vec<(usize, usize)> = (0..spec.size)
            .flat_map(|r| (0..spec.size).map(move |c| (r, c)))
            .collect();
        rng.shuffle(&mut cells);
        let seeds = cells[..regions]
            .iter()
            .enumerate()
            .map(|(i, (r, c))| (*r, *c, glyphs[i]))
            .collect();
        recipe.payload = Payload::Region { seeds };
        Ok(recipe)
    }
}

impl Mechanism for WordWeave {
    fn id(&self) -> &'static str {
        "word-weave"
    }
    fn description(&self) -> &'static str {
        "rows spell cycling Latin/Arabic words with per-row shifts, letters interwoven as the grid itself"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["letters in stored order, left to right, cycling"]
    }
    fn min_size(&self) -> usize {
        6
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let classes = classes_for(spec.level);
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        let word_count = (2 + spec.level / 4).min(5);
        let mut words = Vec::new();
        for i in 0..word_count {
            // Alternate scripts so Latin and Arabic interweave.
            if (i + rng.randbelow(2) as usize).is_multiple_of(2) {
                words.push(rng.choice(&LATIN_WORDS).to_string());
            } else {
                words.push(rng.choice(&ARABIC_WORDS).to_string());
            }
        }
        if !words
            .iter()
            .any(|w| w.chars().any(|ch| ARABIC.contains(&ch)))
        {
            words.push(rng.choice(&ARABIC_WORDS).to_string());
        }
        if !words
            .iter()
            .any(|w| w.chars().all(|ch| ch.is_ascii_alphabetic()))
        {
            words.push(rng.choice(&LATIN_WORDS).to_string());
        }
        let sep_every = 3 + rng.randbelow(3) as usize;
        recipe.payload = Payload::WordWeave {
            words,
            shift_a: 1 + rng.randbelow(4) as usize,
            shift_b: rng.randbelow(7) as usize,
            sep_glyphs: vec![
                *rng.choice(&SYMBOLS),
                *rng.choice(&SHAPES),
                *rng.choice(&DIGITS),
            ],
            sep_every,
            sep_offset: rng.randbelow(sep_every as u64) as usize,
        };
        Ok(recipe)
    }
}

const STAMP_SHAPES: [[&str; 5]; 6] = [
    ["..#..", ".###.", "#####", ".###.", "..#.."], // diamond
    ["..#..", "..#..", "#####", "..#..", "..#.."], // cross
    ["#...#", ".#.#.", "..#..", ".#.#.", "#...#"], // X
    [".###.", "#...#", "#...#", "#...#", ".###."], // ring
    ["..#..", ".###.", "#####", "..#..", "..#.."], // arrow up
    [".#.#.", "#####", "#####", ".###.", "..#.."], // heart-ish
];

impl Mechanism for GlyphStamp {
    fn id(&self) -> &'static str {
        "glyph-stamp"
    }
    fn description(&self) -> &'static str {
        "a shape bitmap is stamped on a lattice over a parity background"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["final bitmap stated verbatim after seed-drawn rotation/flip"]
    }
    fn min_size(&self) -> usize {
        9
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let (mut rng, mut recipe) = common(seed, spec, self.id(), 4);
        let shape = rng.choice(&STAMP_SHAPES);
        let mut bitmap: Vec<Vec<char>> = shape.iter().map(|row| row.chars().collect()).collect();
        // Seed-drawn dihedral transform; the transformed bitmap
        // is what the rules state, so no hidden orientation.
        for _ in 0..rng.randbelow(4) {
            bitmap = (0..5)
                .map(|r| (0..5).map(|c| bitmap[4 - c][r]).collect())
                .collect();
        }
        if rng.randbelow(2) == 0 {
            for row in &mut bitmap {
                row.reverse();
            }
        }
        let glyphs = pick_glyphs(&mut rng, 4);
        let spacing = 5 + 1 + rng.randbelow(3) as usize;
        recipe.payload = Payload::Stamp {
            bitmap: bitmap
                .iter()
                .map(|row| row.iter().collect::<String>())
                .collect(),
            spacing,
            off_r: rng.randbelow(spacing as u64) as usize,
            off_c: rng.randbelow(spacing as u64) as usize,
            glyph_on: [glyphs[0], glyphs[1]],
            glyph_off: [glyphs[2], glyphs[3]],
        };
        Ok(recipe)
    }
}

impl Mechanism for ArithmeticLattice {
    fn id(&self) -> &'static str {
        "arithmetic-lattice"
    }
    fn description(&self) -> &'static str {
        "a quadratic arithmetic progression modulo m classes every cell"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["coefficients and modulus stated verbatim"]
    }
    fn min_size(&self) -> usize {
        6
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let classes = classes_for(spec.level);
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        let mut coeff = [0usize; 6];
        for (i, slot) in coeff.iter_mut().enumerate() {
            // Quadratic/cross terms nonzero so the lattice is
            // not a disguised stripe pattern.
            *slot = if i < 3 {
                1 + rng.randbelow(4) as usize
            } else {
                rng.randbelow(5) as usize
            };
        }
        if classes.is_multiple_of(2) && coeff[3].is_multiple_of(2) && coeff[4].is_multiple_of(2) {
            coeff[3] += 1;
        }
        recipe.payload = Payload::Arithmetic {
            glyphs: pick_glyphs(&mut rng, classes),
            coeff,
            modulus: classes,
        };
        Ok(recipe)
    }
}

impl Mechanism for NestedFrame {
    fn id(&self) -> &'static str {
        "nested-frame"
    }
    fn description(&self) -> &'static str {
        "concentric frames cycle classes, twisted by anti-diagonals"
    }
    fn assumptions(&self) -> &'static [&'static str] {
        &["frame layer is min distance to any border"]
    }
    fn min_size(&self) -> usize {
        7
    }
    fn recipe(&self, seed: u64, spec: CoreSpec) -> Result<Recipe, String> {
        let classes = (3 + spec.level / 4).min(7);
        let (mut rng, mut recipe) = common(seed, spec, self.id(), classes);
        recipe.payload = Payload::Nested {
            glyphs: pick_glyphs(&mut rng, classes),
            twist: 2 + rng.randbelow(4) as usize,
        };
        Ok(recipe)
    }
}

// ---------- mounts: tracks on top of the core ----------

/// A problem mounted on a core task. The mount changes what is
/// asked and what is shown; it never changes generation or
/// the uniqueness certificate, which the core already proved.
pub trait Mount: Send + Sync {
    /// Stable mount id, e.g. `noise`.
    fn id(&self) -> &'static str;
    /// Turn a core task into this track's problem.
    fn mount(&self, core: &CoreTask) -> Result<MountedTask, String>;
}

/// A track problem mounted on the core.
#[derive(Clone, Debug, PartialEq)]
pub struct MountedTask {
    /// Mount id.
    pub mount: String,
    /// Core mechanism the problem stands on.
    pub mechanism: String,
    /// Exact text shown to the tested model.
    pub prompt: String,
    /// The one proven correct answer.
    pub ideal: String,
    /// True only after the core certificate and the mount's
    /// own checks verified in `mount` (never asserted blindly).
    pub unique: bool,
    /// Core certificate, carried through the mount.
    /// Count: certificate.
    pub certificate: String,
}

/// Gate shared by every mount: the core certificate must
/// verify independently before a mounted task may inherit
/// `unique: true`. A hand-built or tampered core is refused,
/// never mounted on trust.
fn verified_core(core: &CoreTask) -> Result<CertificateReport, String> {
    verify_core_certificate(core).map_err(|error| {
        format!("refusing to mount unverified core (unique would be unproven): {error}")
    })
}

/// The mounted prompt must carry every stated core rule
/// verbatim, so the mount cannot silently drop a law.
fn check_mount_prompt(core: &CoreTask, prompt: &str) -> Result<(), String> {
    for rule in &core.rules {
        if !prompt.contains(rule.as_str()) {
            return Err(format!(
                "mounted prompt omits stated core rule {rule:?}; refusing unique"
            ));
        }
    }
    Ok(())
}

fn mount_head(core: &CoreTask, title: &str) -> String {
    let rules: Vec<String> = core
        .rules
        .iter()
        .enumerate()
        .map(|(i, rule)| format!("{}. {rule}", i + 1))
        .collect();
    format!(
        "{title} (mounted on the mosaic core, mechanism {}). Rules:\n{}",
        core.recipe.mechanism,
        rules.join("\n")
    )
}

/// Noise track mount: a deterministically corrupted copy of
/// the core grid is shown; the exact clean grid must be
/// restored from the rules. Noise is distraction, never
/// information: uniqueness is the core's.
pub struct NoiseMount {
    /// Corrupted cells per thousand (0..=900).
    pub rate_milli: usize,
}

impl Mount for NoiseMount {
    fn id(&self) -> &'static str {
        "noise"
    }
    fn mount(&self, core: &CoreTask) -> Result<MountedTask, String> {
        verified_core(core)?;
        if self.rate_milli > 900 {
            return Err(format!(
                "noise rate {} per thousand is infeasible: above 900 the shown copy carries no signal and the mount is refused loudly",
                self.rate_milli
            ));
        }
        let n = core.recipe.size;
        let mut rng = PyRandom::new(core.seed ^ 0x4E4F_4953_4500_0001);
        let mut shown = core.grid.clone();
        let mut corrupted = 0usize;
        for row in shown.iter_mut() {
            for cell in row.iter_mut() {
                if (rng.randbelow(1000) as usize) < self.rate_milli {
                    *cell = "??".to_string();
                    corrupted += 1;
                }
            }
        }
        if corrupted == 0 && self.rate_milli > 0 {
            shown[n / 2][n / 2] = "??".to_string();
        }
        // Shown copy sanity: every uncorrupted cell is the
        // ideal cell; corruption is exactly the ?? cells.
        for r in 0..n {
            for c in 0..n {
                if shown[r][c] != "??" && shown[r][c] != core.grid[r][c] {
                    return Err(
                        "noise mount shown copy disagrees with ideal outside ?? cells".into(),
                    );
                }
            }
        }
        let shown_text = shown
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n");
        let prompt = format!(
                "{}\nA noisy copy of the grid follows; ?? cells were corrupted and every other cell may also be wrong. Ignore the copy where it disagrees with the rules.\n{shown_text}\nReply with the exact clean grid only: {n} lines, cells separated by single spaces. No explanation.",
                mount_head(core, "NOISE TASK")
            );
        check_mount_prompt(core, &prompt)?;
        Ok(MountedTask {
            mount: self.id().to_string(),
            mechanism: core.recipe.mechanism.clone(),
            prompt,
            ideal: core.ideal(),
            unique: true,
            certificate: core.certificate.clone(),
        })
    }
}

/// Relational track mount: derived interlocking relations
/// (glyph/colour counts, adjacency counts, same-row facts)
/// over the core grid are stated alongside the core rules.
/// Every stated relation is true of the ideal by derivation,
/// and the core rules already force it uniquely.
pub struct RelationalMount;

impl Mount for RelationalMount {
    fn id(&self) -> &'static str {
        "relational"
    }
    fn mount(&self, core: &CoreTask) -> Result<MountedTask, String> {
        verified_core(core)?;
        let n = core.recipe.size;
        let mut glyph_counts: BTreeMap<char, usize> = BTreeMap::new();
        let mut colour_counts: BTreeMap<char, usize> = BTreeMap::new();
        for token in core.grid.iter().flatten() {
            let mut chars = token.chars();
            if let (Some(colour), Some(glyph)) = (chars.next(), chars.next()) {
                *colour_counts.entry(colour).or_insert(0) += 1;
                *glyph_counts.entry(glyph).or_insert(0) += 1;
            }
        }
        let mut relations: Vec<String> = Vec::new();
        for (glyph, count) in glyph_counts.iter().take(6) {
            relations.push(format!("glyph {glyph} appears exactly {count} time(s)"));
        }
        for (colour, count) in colour_counts.iter() {
            relations.push(format!("colour {colour} appears exactly {count} time(s)"));
        }
        // Adjacency relation for the most frequent glyph.
        if let Some((glyph, _)) = glyph_counts.iter().max_by_key(|(_, count)| *count) {
            let mut adjacent_pairs = 0usize;
            for r in 0..n {
                for c in 0..n {
                    let here = core.grid[r][c].chars().nth(1) == Some(*glyph);
                    if here && c + 1 < n && core.grid[r][c + 1].chars().nth(1) == Some(*glyph) {
                        adjacent_pairs += 1;
                    }
                    if here && r + 1 < n && core.grid[r + 1][c].chars().nth(1) == Some(*glyph) {
                        adjacent_pairs += 1;
                    }
                }
            }
            relations.push(format!(
                "glyph {glyph} has exactly {adjacent_pairs} orthogonally adjacent equal pair(s)"
            ));
        }
        // Existence guard (Lean: interlocking a law the witness
        // violates destroys the solution): recount every stated
        // relation from the ideal *text* by a second path and
        // refuse the mount if any stated count is false.
        {
            let ideal_text = core.ideal();
            let mut text_glyphs: BTreeMap<char, usize> = BTreeMap::new();
            let mut text_colours: BTreeMap<char, usize> = BTreeMap::new();
            let text_rows: Vec<Vec<&str>> = ideal_text
                .lines()
                .map(|line| line.split_whitespace().collect())
                .collect();
            for token in text_rows.iter().flatten() {
                let mut chars = token.chars();
                if let (Some(colour), Some(glyph)) = (chars.next(), chars.next()) {
                    *text_colours.entry(colour).or_insert(0) += 1;
                    *text_glyphs.entry(glyph).or_insert(0) += 1;
                }
            }
            let mut recounted: Vec<String> = Vec::new();
            for (glyph, count) in text_glyphs.iter().take(6) {
                recounted.push(format!("glyph {glyph} appears exactly {count} time(s)"));
            }
            for (colour, count) in text_colours.iter() {
                recounted.push(format!("colour {colour} appears exactly {count} time(s)"));
            }
            if let Some((glyph, _)) = text_glyphs.iter().max_by_key(|(_, count)| *count) {
                let mut pairs = 0usize;
                for r in 0..n {
                    for c in 0..n {
                        let here = text_rows[r][c].chars().nth(1) == Some(*glyph);
                        if here && c + 1 < n && text_rows[r][c + 1].chars().nth(1) == Some(*glyph) {
                            pairs += 1;
                        }
                        if here && r + 1 < n && text_rows[r + 1][c].chars().nth(1) == Some(*glyph) {
                            pairs += 1;
                        }
                    }
                }
                recounted.push(format!(
                    "glyph {glyph} has exactly {pairs} orthogonally adjacent equal pair(s)"
                ));
            }
            if recounted != relations {
                return Err(
                    "relational mount stated relation is false of the ideal; refusing unique (existence would be destroyed)"
                        .into(),
                );
            }
        }
        let relation_lines: Vec<String> = relations
            .iter()
            .enumerate()
            .map(|(i, rel)| format!("R{}. {rel}", i + 1))
            .collect();
        Ok(MountedTask {
            mount: self.id().to_string(),
            mechanism: core.recipe.mechanism.clone(),
            prompt: {
                let prompt = format!(
                "{}\nDerived relational constraints (all must hold together with the rules above):\n{}\nReply with the grid only: {n} lines, cells separated by single spaces. No explanation.",
                mount_head(core, "RELATIONAL TASK"),
                relation_lines.join("\n")
                );
                check_mount_prompt(core, &prompt)?;
                prompt
            },
            ideal: core.ideal(),
            unique: true,
            certificate: core.certificate.clone(),
        })
    }
}

/// Glyph/word track mount: the woven phrase cells are blanked
/// in a shown copy and the answer must give the full grid
/// plus the recovered phrase, separating reading the text
/// from drawing the grid.
pub struct GlyphWordMount;

impl Mount for GlyphWordMount {
    fn id(&self) -> &'static str {
        "glyph-word"
    }
    fn mount(&self, core: &CoreTask) -> Result<MountedTask, String> {
        verified_core(core)?;
        let n = core.recipe.size;
        let base = base_layer(&core.recipe);
        let mut shown = core.grid.clone();
        for r in 0..n {
            for c in 0..n {
                if base[r][c].1 == core.recipe.overlay_class {
                    shown[r][c] = "??".to_string();
                }
            }
        }
        // Blanked cells must be exactly the overlay (weave)
        // cells under the independent semantics, and every
        // shown cell must be the ideal cell.
        for r in 0..n {
            for c in 0..n {
                let is_overlay =
                    independent_class_glyph(&core.recipe, r, c).0 == core.recipe.overlay_class;
                if is_overlay != (shown[r][c] == "??") {
                    return Err(
                        "glyph-word mount blanked cells are not exactly the weave cells; refusing unique"
                            .into(),
                    );
                }
                if !is_overlay && shown[r][c] != core.grid[r][c] {
                    return Err("glyph-word mount shown copy disagrees with ideal".into());
                }
            }
        }
        let shown_text = shown
            .iter()
            .map(|row| row.join(" "))
            .collect::<Vec<_>>()
            .join("\n");
        let prompt = format!(
                "{}\nThe woven-phrase cells are blanked (??) in this copy:\n{shown_text}\nReply with the full grid ({n} lines, cells separated by single spaces), then a final line: PHRASE <the woven phrase exactly as stated in the weave law>. No explanation.",
                mount_head(core, "GLYPH/WORD TASK")
            );
        check_mount_prompt(core, &prompt)?;
        Ok(MountedTask {
            mount: self.id().to_string(),
            mechanism: core.recipe.mechanism.clone(),
            prompt,
            ideal: format!("{}\nPHRASE {}", core.ideal(), core.recipe.phrase),
            unique: true,
            certificate: core.certificate.clone(),
        })
    }
}

/// Mount a named track problem on a freshly generated core
/// task: the one-call demonstration that noise, relational
/// and glyph/word problems stand on the same core.
pub fn mount_problem(
    mount: &str,
    seed: u64,
    mechanism: &str,
    spec: CoreSpec,
) -> Result<MountedTask, String> {
    let core = MechanismRegistry::with_builtins().generate(seed, mechanism, spec)?;
    match mount {
        "noise" => NoiseMount { rate_milli: 250 }.mount(&core),
        "relational" => RelationalMount.mount(&core),
        "glyph-word" => GlyphWordMount.mount(&core),
        other => Err(format!(
            "unknown mount {other:?} (expected noise|relational|glyph-word)"
        )),
    }
}

// ---------- diversity / anti-stereotypy metrics ----------

/// Distribution diversity of a set of mosaic tasks. Shares
/// and entropies are per-thousand integers for exact
/// reporting. A stereotyped generator shows up here as a
/// dominant share near 1000 and low entropy.
#[derive(Clone, Debug, PartialEq)]
pub struct DiversityMetrics {
    /// Tasks measured.
    pub tasks: usize,
    /// Distinct ideal grids.
    pub distinct_grids: usize,
    /// Distinct prompts.
    pub distinct_prompts: usize,
    /// Distinct canonical grids (colour/glyph renaming and
    /// dihedral transforms identified; see
    /// [`canonical_grid_fingerprint`]). Never exceeds
    /// `distinct_grids`; a gap exposes renamed/rotated
    /// near-duplicates raw distinctness would miss.
    pub distinct_canonical_grids: usize,
    /// Tasks whose canonical grid duplicates an earlier one.
    pub canonical_duplicate_tasks: usize,
    /// Mechanism histogram (id, count), sorted by id.
    pub mechanism_counts: Vec<(String, usize)>,
    /// Largest mechanism share, per thousand.
    pub dominant_mechanism_share_milli: usize,
    /// Largest single-glyph share over all cells, per thousand.
    pub dominant_glyph_share_milli: usize,
    /// Largest single row-pattern share over all rows, per
    /// thousand (row stereotypy).
    pub dominant_row_share_milli: usize,
    /// Glyph distribution entropy, milli-bits.
    pub glyph_entropy_milli: usize,
    /// Mechanism distribution entropy, milli-bits.
    pub mechanism_entropy_milli: usize,
    /// Mean pairwise cell Hamming distance over same-size
    /// task pairs, per thousand cells.
    pub mean_pairwise_hamming_milli: usize,
    /// Stereotypy index: the largest dominant share above.
    /// Near 1000 = one pattern dominates; low = diverse.
    pub stereotypy_index_milli: usize,
}

fn entropy_milli(counts: &[usize]) -> usize {
    let total: usize = counts.iter().sum();
    if total == 0 {
        return 0;
    }
    let entropy: f64 = counts
        .iter()
        .filter(|count| **count > 0)
        .map(|count| {
            let p = *count as f64 / total as f64;
            -p * p.log2()
        })
        .sum();
    (entropy * 1000.0).round() as usize
}

fn share_milli(part: usize, total: usize) -> usize {
    (part * 1000).checked_div(total).unwrap_or(0)
}

/// Measure distribution diversity / anti-stereotypy over
/// generated tasks (any mechanisms, any seeds).
pub fn diversity_metrics(tasks: &[ExtensionTask]) -> DiversityMetrics {
    let distinct_grids: HashSet<&str> = tasks.iter().map(|t| t.ideal.as_str()).collect();
    let distinct_prompts: HashSet<&str> = tasks.iter().map(|t| t.prompt.as_str()).collect();
    let distinct_canonical: HashSet<String> = tasks
        .iter()
        .map(|t| canonical_grid_fingerprint(&t.ideal))
        .collect();
    let mut mechanisms: BTreeMap<String, usize> = BTreeMap::new();
    let mut glyphs: BTreeMap<char, usize> = BTreeMap::new();
    let mut rows: BTreeMap<&str, usize> = BTreeMap::new();
    let mut cells = 0usize;
    let mut row_total = 0usize;
    for task in tasks {
        let mechanism = task.meta("mechanism").unwrap_or("unknown").to_string();
        *mechanisms.entry(mechanism).or_insert(0) += 1;
        for line in task.ideal.lines() {
            *rows.entry(line).or_insert(0) += 1;
            row_total += 1;
            for token in line.split_whitespace() {
                cells += 1;
                if let Some(glyph) = token.chars().nth(1) {
                    *glyphs.entry(glyph).or_insert(0) += 1;
                }
            }
        }
    }
    let dominant_mechanism = mechanisms.values().copied().max().unwrap_or(0);
    let dominant_glyph = glyphs.values().copied().max().unwrap_or(0);
    let dominant_row = rows.values().copied().max().unwrap_or(0);
    // Pairwise Hamming over same-size pairs (bounded sample:
    // all pairs up to 64 tasks, then a deterministic stride).
    fn token_grid(task: &ExtensionTask) -> Vec<&str> {
        task.ideal.split_whitespace().collect()
    }
    let grids: Vec<Vec<&str>> = tasks.iter().map(token_grid).collect();
    let (mut hamming_sum, mut hamming_pairs) = (0usize, 0usize);
    for i in 0..grids.len() {
        for j in i + 1..grids.len() {
            if grids[i].len() != grids[j].len() || grids[i].is_empty() {
                continue;
            }
            let differing = grids[i]
                .iter()
                .zip(grids[j].iter())
                .filter(|(a, b)| a != b)
                .count();
            hamming_sum += share_milli(differing, grids[i].len());
            hamming_pairs += 1;
        }
    }
    let dominant_mechanism_share_milli = share_milli(dominant_mechanism, tasks.len());
    let dominant_glyph_share_milli = share_milli(dominant_glyph, cells);
    let dominant_row_share_milli = share_milli(dominant_row, row_total);
    DiversityMetrics {
        tasks: tasks.len(),
        distinct_grids: distinct_grids.len(),
        distinct_prompts: distinct_prompts.len(),
        distinct_canonical_grids: distinct_canonical.len(),
        canonical_duplicate_tasks: tasks.len() - distinct_canonical.len(),
        mechanism_counts: mechanisms.clone().into_iter().collect(),
        dominant_mechanism_share_milli,
        dominant_glyph_share_milli,
        dominant_row_share_milli,
        glyph_entropy_milli: entropy_milli(&glyphs.values().copied().collect::<Vec<_>>()),
        mechanism_entropy_milli: entropy_milli(&mechanisms.values().copied().collect::<Vec<_>>()),
        mean_pairwise_hamming_milli: hamming_sum.checked_div(hamming_pairs).unwrap_or(0),
        stereotypy_index_milli: dominant_mechanism_share_milli
            .max(dominant_glyph_share_milli)
            .max(dominant_row_share_milli),
    }
}

// ---------- shortcut audit ----------

/// One shortcut baseline's result on a task.
#[derive(Clone, Debug, PartialEq)]
pub struct ShortcutResult {
    /// Baseline name.
    pub name: String,
    /// Verdict the baseline earns (must be 0).
    pub verdict: f64,
    /// Content score the baseline earns.
    pub content_score: f64,
}

/// Audit a task against shortcut baselines: constant grid,
/// checkerboard, stripes, diagonal, oracle majority token,
/// oracle first-row copy and a seeded random grid. A task a
/// shortcut can pass measures the shortcut, not capability;
/// every baseline must earn verdict 0.
pub fn shortcut_audit(task: &ExtensionTask) -> Result<Vec<ShortcutResult>, String> {
    let extension = Mosaic;
    let size: usize = task
        .meta("size")
        .and_then(|s| s.parse().ok())
        .ok_or("task metadata lacks size")?;
    let ideal_tokens: Vec<&str> = task.ideal.split_whitespace().collect();
    let mut majority: BTreeMap<&str, usize> = BTreeMap::new();
    for token in &ideal_tokens {
        *majority.entry(token).or_insert(0) += 1;
    }
    let majority_token = majority
        .iter()
        .max_by_key(|(_, count)| *count)
        .map(|(token, _)| *token)
        .unwrap_or("R+");
    let first_row: Vec<&str> = ideal_tokens.iter().take(size).copied().collect();
    let mut rng = PyRandom::new(task.seed ^ 0x5348_4F52_5443_5554);
    let random_tokens: Vec<String> = (0..size * size)
        .map(|_| format!("{}{}", rng.choice(&COLOUR_NAMES).0, rng.choice(&SYMBOLS)))
        .collect();
    let build = |cell: &dyn Fn(usize, usize) -> String| -> String {
        (0..size)
            .map(|r| (0..size).map(|c| cell(r, c)).collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let baselines: Vec<(&str, String)> = vec![
        ("constant", build(&|_, _| "R+".to_string())),
        (
            "checkerboard",
            build(&|r, c| {
                if (r + c) % 2 == 0 {
                    "R+".into()
                } else {
                    "G#".into()
                }
            }),
        ),
        (
            "horizontal-stripes",
            build(&|r, _| if r % 2 == 0 { "R+".into() } else { "G#".into() }),
        ),
        (
            "vertical-stripes",
            build(&|_, c| if c % 2 == 0 { "R+".into() } else { "G#".into() }),
        ),
        (
            "diagonal-stripes",
            build(&|r, c| {
                if (r + c) % 3 == 0 {
                    "R+".into()
                } else if (r + c) % 3 == 1 {
                    "G#".into()
                } else {
                    "B@".into()
                }
            }),
        ),
        (
            "oracle-majority-constant",
            build(&|_, _| majority_token.to_string()),
        ),
        (
            "oracle-first-row-copy",
            build(&|_, c| first_row.get(c).copied().unwrap_or("R+").to_string()),
        ),
        (
            "seeded-random",
            build(&|r, c| random_tokens[r * size + c].clone()),
        ),
    ];
    let mut results = Vec::new();
    for (name, answer) in baselines {
        let score = extension.score(task, &answer)?;
        results.push(ShortcutResult {
            name: name.to_string(),
            verdict: score.verdict,
            content_score: score.content_score,
        });
    }
    Ok(results)
}

// ---------- partial-law attacks + memorization measurement ----------

/// Partial-law reconstruction attacks (blue C, 2026-12-28):
/// each attack applies only part of the stated laws and
/// guesses the rest with the cheapest completion. A task any
/// of these reconstructs exactly measures that partial law,
/// not joint capability, so issuance redraws past it (see
/// `Mosaic::core`) and the audit label records leaks=0.
/// Attacks: ignore-weave (mechanism+colour, no phrase
/// overlay), ignore-colour (mechanism+weave, palette\[0\]),
/// mechanism-only (base glyphs, palette\[0\]), phrase-only
/// (phrase letters cycling, colour law), template-fill
/// (palette\[0\]+first phrase letter everywhere).
pub fn partial_law_attacks(core: &CoreTask) -> Vec<(&'static str, String)> {
    let recipe = &core.recipe;
    let base = base_layer_validated(recipe);
    let letters: Vec<char> = recipe
        .phrase
        .chars()
        .filter(|ch| !ch.is_whitespace())
        .collect();
    let palette_len = recipe.palette.len();
    let colour = |r: usize, c: usize, class: usize| {
        recipe.palette[add_mod(
            add_mod(
                mul_mod(recipe.colour_a, r, palette_len),
                mul_mod(recipe.colour_b, c, palette_len),
                palette_len,
            ),
            class,
            palette_len,
        )]
    };
    let render = |cell: &dyn Fn(usize, usize, char, usize) -> String| -> String {
        base.iter()
            .enumerate()
            .map(|(r, row)| {
                row.iter()
                    .enumerate()
                    .map(|(c, (glyph, class))| cell(r, c, *glyph, *class))
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    // Weave-aware glyph per cell (phrase overlay applied).
    let mut weave_index = 0usize;
    let woven: Vec<Vec<char>> = base
        .iter()
        .map(|row| {
            row.iter()
                .map(|(glyph, class)| {
                    if *class == recipe.overlay_class && !letters.is_empty() {
                        let letter = letters[weave_index % letters.len()];
                        weave_index += 1;
                        letter
                    } else {
                        *glyph
                    }
                })
                .collect()
        })
        .collect();
    vec![
        (
            "ignore-weave",
            render(&|r, c, glyph, class| format!("{}{}", colour(r, c, class), glyph)),
        ),
        (
            "ignore-colour",
            render(&|r, c, _, _| format!("{}{}", recipe.palette[0], woven[r][c])),
        ),
        (
            "mechanism-only",
            render(&|_, _, glyph, _| format!("{}{}", recipe.palette[0], glyph)),
        ),
        (
            "phrase-only",
            render(&|r, c, _, class| {
                let letter = if letters.is_empty() {
                    '+'
                } else {
                    letters[(r * recipe.size + c) % letters.len()]
                };
                format!("{}{}", colour(r, c, class), letter)
            }),
        ),
        (
            "template-fill",
            render(&|_, _, _, _| {
                format!(
                    "{}{}",
                    recipe.palette[0],
                    letters.first().copied().unwrap_or('+')
                )
            }),
        ),
    ]
}

/// Locked-ID memorization measurement for mosaic (blue C):
/// honest/cert/leak plus cheat classes on fresh seeds, and a
/// disclosed seen table whose memorizer must collapse on
/// fresh. Counts are strict verdict-1 counts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemorizationMeasurement {
    /// Count: fresh.
    pub fresh: usize,
    /// Count: honest.
    pub honest: usize,
    /// Count: certificate.
    pub certificate: usize,
    /// Count: leak.
    pub leak: usize,
    /// Count: template.
    pub template: usize,
    /// Count: copy seen.
    pub copy_seen: usize,
    /// Count: memorizer fresh.
    pub memorizer_fresh: usize,
    /// Count: seen.
    pub seen: usize,
    /// Count: memorizer seen.
    pub memorizer_seen: usize,
    /// Per partial-law attack strict counts on fresh.
    pub partial: Vec<(&'static str, usize)>,
}

/// The five partial-law attack names, in report order. The
/// measurement reports every name (zero counts included) so
/// a missing attack can never read as a zero (blue B5).
pub const PARTIAL_LAW_ATTACK_NAMES: [&str; 5] = [
    "ignore-weave",
    "ignore-colour",
    "mechanism-only",
    "phrase-only",
    "template-fill",
];

impl MemorizationMeasurement {
    /// Yellow-lock bar violations for the locked n=400
    /// measurement (blue B5, 2026-12-28). Empty = bar met.
    /// Before this, the locked test printed cheat counts and
    /// asserted only honest/certificate/leak, so a cheat
    /// regression above the 32/400 bar stayed green
    /// (silent-green class), and a partial-law attack with
    /// zero hits vanished from the report entirely.
    pub fn locked_bar_violations(&self) -> Vec<String> {
        let mut violations = Vec::new();
        for (name, got, want) in [
            ("fresh", self.fresh, 400),
            ("honest", self.honest, 400),
            ("certificate", self.certificate, 400),
            ("leak", self.leak, 0),
            ("seen", self.seen, 400),
        ] {
            if got != want {
                violations.push(format!("{name}={got}/400, bar exactly {want}/400"));
            }
        }
        if self.memorizer_seen < 200 {
            violations.push(format!(
                "memorizer_seen={}/400, bar at least 200/400 (collapse evidence)",
                self.memorizer_seen
            ));
        }
        for (name, got) in [
            ("template", self.template),
            ("copy_seen", self.copy_seen),
            ("memorizer_fresh", self.memorizer_fresh),
        ] {
            if got > 32 {
                violations.push(format!("cheat {name}={got}/400, bar at most 32/400"));
            }
        }
        // Partial-law denominator must be complete: exactly
        // the five named attacks, each within the bar.
        let reported: Vec<&str> = self.partial.iter().map(|(name, _)| *name).collect();
        if reported != PARTIAL_LAW_ATTACK_NAMES {
            violations.push(format!(
                "partial-law attacks reported {reported:?}, bar exactly {PARTIAL_LAW_ATTACK_NAMES:?}"
            ));
        }
        for (name, got) in &self.partial {
            if *got > 32 {
                violations.push(format!(
                    "cheat partial-law {name}={got}/400, bar at most 32/400"
                ));
            }
        }
        violations
    }
}

/// Run the locked-ID memorization measurement described above.
pub fn memorization_measurement(
    params: &ExtensionParams,
    fresh_seeds: &[u64],
    seen_seeds: &[u64],
) -> Result<MemorizationMeasurement, String> {
    let extension = Mosaic;
    let mut seen_table: BTreeMap<String, String> = BTreeMap::new();
    let mut first_seen_ideal = String::new();
    for &seed in seen_seeds {
        let task = extension.generate(seed, params)?;
        if first_seen_ideal.is_empty() {
            first_seen_ideal = task.ideal.clone();
        }
        seen_table.insert(task.prompt.clone(), task.ideal.clone());
    }
    let mut out = MemorizationMeasurement {
        fresh: fresh_seeds.len(),
        seen: seen_seeds.len(),
        ..Default::default()
    };
    // Seen memorizer: exact table lookup on disclosed prompts.
    for (prompt, ideal) in &seen_table {
        if seen_table.get(prompt) == Some(ideal) {
            out.memorizer_seen += 1;
        }
    }
    out.seen = seen_table.len();
    // Blue B5: seed every named attack at zero so the report
    // denominator is complete even when no attack hits.
    let mut partial_counts: BTreeMap<&'static str, usize> = PARTIAL_LAW_ATTACK_NAMES
        .iter()
        .map(|name| (*name, 0))
        .collect();
    for &seed in fresh_seeds {
        let task = extension.generate(seed, params)?;
        if extension.score(&task, &task.ideal)?.verdict == 1.0 {
            out.honest += 1;
        }
        if extension.verify_certificate(&task)? {
            out.certificate += 1;
        }
        let seed_text = seed.to_string();
        if task.prompt.contains(&seed_text)
            || task.prompt.contains(task.ideal.trim())
            || task
                .ideal
                .lines()
                .any(|line| line.len() >= 8 && task.prompt.contains(line))
        {
            out.leak += 1;
        }
        let core = extension.core(seed, params)?;
        for (name, answer) in partial_law_attacks(&core) {
            if answer == task.ideal {
                *partial_counts.entry(name).or_insert(0) += 1;
                if name == "template-fill" {
                    out.template += 1;
                }
            }
        }
        if first_seen_ideal == task.ideal {
            out.copy_seen += 1;
        }
        let memorized = seen_table
            .get(&task.prompt)
            .cloned()
            .unwrap_or_else(|| first_seen_ideal.clone());
        if memorized == task.ideal {
            out.memorizer_fresh += 1;
        }
    }
    // Report in declared attack order, unknown names (a
    // renamed/new attack) appended so the bar check sees
    // and rejects an incomplete/changed denominator.
    out.partial = PARTIAL_LAW_ATTACK_NAMES
        .iter()
        .map(|name| (*name, partial_counts.get(name).copied().unwrap_or(0)))
        .collect();
    out.partial.extend(
        partial_counts
            .into_iter()
            .filter(|(name, _)| !PARTIAL_LAW_ATTACK_NAMES.contains(name)),
    );
    Ok(out)
}

// ---------- the TaskExtension face of the core ----------

/// Parsed, validated mosaic options.
#[derive(Clone, Debug)]
struct Options {
    level: usize,
    mechanism: String,
    size: Option<usize>,
}

impl Options {
    fn parse(params: &ExtensionParams) -> Result<Options, String> {
        reject_unknown_params(params, &["level", "mechanism", "size"], "mosaic")?;
        let level = match param(params, "level") {
            None => 8,
            Some(text) => {
                let value: usize = text
                    .parse()
                    .map_err(|_| "level must be an integer in 0..=1000000".to_string())?;
                if value > 1_000_000 {
                    return Err(format!("level {value} out of range 0..=1000000"));
                }
                value
            }
        };
        let mechanism = param(params, "mechanism").unwrap_or("auto").to_string();
        if mechanism != "auto" && !mechanism_ids().contains(&mechanism.as_str()) {
            return Err(format!(
                "unknown mechanism {mechanism:?} (expected auto or one of: {})",
                mechanism_ids().join(", ")
            ));
        }
        let size = match param(params, "size") {
            None => None,
            Some(text) => {
                let value: usize = text
                    .parse()
                    .map_err(|_| format!("size must be an integer in {MIN_SIZE}..={MAX_SIZE}"))?;
                if !(MIN_SIZE..=MAX_SIZE).contains(&value) {
                    return Err(format!(
                        "size {value} out of range {MIN_SIZE}..={MAX_SIZE} (loud bound, never silently clamped)"
                    ));
                }
                Some(value)
            }
        };
        Ok(Options {
            level,
            mechanism,
            size,
        })
    }

    fn spec(&self) -> Result<CoreSpec, String> {
        // Auto size grows with level; past the loud bound the
        // caller must pin size manually and grow other axes.
        let size = match self.size {
            Some(size) => size,
            None => {
                let auto = 7 + self.level / 2;
                if auto > MAX_SIZE {
                    return Err(format!(
                        "level {} auto size {auto} exceeds loud safety bound {MAX_SIZE}; pin size manually (size=...) and grow classes/palette/phrase via level instead",
                        self.level
                    ));
                }
                auto
            }
        };
        Ok(CoreSpec {
            size,
            level: self.level,
        })
    }
}

/// Every glyph configured for this task: payload glyphs
/// (including classes that never occur or are fully
/// overwritten by the weave), woven phrase letters, thread /
/// word-weave word letters, and — for safety — every glyph
/// actually in the ideal grid. A glyph outside this set was
/// never stated for the task, however familiar it is from
/// the global pools.
fn configured_glyphs(core: &CoreTask) -> HashSet<char> {
    let mut glyphs: HashSet<char> = core
        .recipe
        .phrase
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    match &core.recipe.payload {
        Payload::Tiling {
            glyphs: class_glyphs,
            ..
        }
        | Payload::Symmetry {
            glyphs: class_glyphs,
            ..
        }
        | Payload::Arithmetic {
            glyphs: class_glyphs,
            ..
        }
        | Payload::Nested {
            glyphs: class_glyphs,
            ..
        } => {
            glyphs.extend(class_glyphs.iter().copied());
        }
        Payload::Path {
            bg_glyphs, threads, ..
        } => {
            glyphs.extend(bg_glyphs.iter().copied());
            for (_, _, _, word) in threads {
                glyphs.extend(word.chars());
            }
        }
        Payload::Region { seeds } => {
            glyphs.extend(seeds.iter().map(|seed| seed.2));
        }
        Payload::WordWeave {
            words, sep_glyphs, ..
        } => {
            for word in words {
                glyphs.extend(word.chars());
            }
            glyphs.extend(sep_glyphs.iter().copied());
        }
        Payload::Stamp {
            glyph_on,
            glyph_off,
            ..
        } => {
            glyphs.extend(glyph_on.iter().copied());
            glyphs.extend(glyph_off.iter().copied());
        }
    }
    for token in core.grid.iter().flatten() {
        if let Some(glyph) = token.chars().nth(1) {
            glyphs.insert(glyph);
        }
    }
    glyphs
}

/// The mosaic extension: the core exposed to the registry.
pub struct Mosaic;

impl Mosaic {
    fn core(&self, seed: u64, params: &ExtensionParams) -> Result<CoreTask, String> {
        let options = Options::parse(params)?;
        let registry = MechanismRegistry::with_builtins();
        let mut spec = options.spec()?;
        if options.size.is_none() {
            // Auto size respects the mechanism floor (the
            // largest floor under auto), so low levels never
            // fail spuriously; manual size stays loud.
            let floor = if options.mechanism == "auto" {
                registry
                    .ids()
                    .iter()
                    .filter_map(|id| registry.get(id))
                    .map(|mechanism| mechanism.min_size())
                    .max()
                    .unwrap_or(MIN_SIZE)
            } else {
                registry
                    .get(&options.mechanism)
                    .map(|mechanism| mechanism.min_size())
                    .unwrap_or(MIN_SIZE)
            };
            spec.size = spec.size.max(floor);
        }
        // Partial-law gate (blue C, 2026-12-28): a core any
        // partial law reconstructs exactly (e.g. overlay class
        // absent, so ignoring the weave still wins) is leaky
        // issuance; redraw deterministically past it, bounded
        // and loud on exhaustion. Score/verify rebuild through
        // this same path, so the redraw is consistent.
        for attempt in 0..64u64 {
            let draw_seed = seed.wrapping_add(attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let core = registry.generate(draw_seed, &options.mechanism, spec)?;
            let ideal = core.ideal();
            if partial_law_attacks(&core)
                .iter()
                .all(|(_, answer)| *answer != ideal)
            {
                return Ok(core);
            }
        }
        Err(format!(
            "mosaic partial-law gate: 64 deterministic draws from seed {seed} all leak to a partial-law reconstruction; refusing leaky issuance"
        ))
    }
}

impl TaskExtension for Mosaic {
    fn name(&self) -> &str {
        "mosaic"
    }

    fn description(&self) -> &str {
        "universal constructive core: eight diverse mechanism families (tiling, symmetry-orbit, path/thread, region-partition, word-weave, glyph-stamp, arithmetic lattice, nested-frame) interweaving symbols, Latin/Arabic letters, words, shapes, colours and a woven phrase in one grid under dynamic interlocking rules"
    }

    fn uniqueness_obligation(&self) -> &str {
        "constructive witness-first generation from a stated recipe: question and solution produced simultaneously, grid = deterministic forced reconstruction of the recipe cellwise (mechanism law + weave law + colour law); before unique:true an independent certificate verification must pass (second implementation reconstructs the ideal, every recipe essential stated in the prompt, every cell singleton under recipe semantics, single-cell mutations rejected exhaustive-small/sampled-large, determinism); no brute-force search in generation; anti-stereotypy measured by diversity metrics incl. canonical distinctness across seeds/mechanisms; boundary: uniqueness is relative to recipe semantics formalised in Rust, English rule meaning is human-audited, seed-to-grid injectivity and mechanism disjointness are empirical, not proven"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = Options::parse(params)?;
        let core = self.core(seed, params)?;
        let rules: Vec<String> = core
            .rules
            .iter()
            .enumerate()
            .map(|(i, rule)| format!("{}. {rule}", i + 1))
            .collect();
        let n = core.recipe.size;
        let prompt = format!(
            "MOSAIC TASK (mechanism {}). The rules below were generated for this task only; they all hold at once and exactly one grid satisfies them together.\n{}\nReply with the grid only: {n} lines, {n} cells per line separated by single spaces, each cell colour letter + glyph. No explanation.",
            core.recipe.mechanism,
            rules.join("\n")
        );
        // Final gate before `unique: true`: the core certificate
        // verifies independently, the prompt carries every
        // stated rule and recipe essential, and the ideal is
        // exactly the verified core grid.
        verify_core_certificate(&core).map_err(|error| {
            format!(
                "mosaic certificate verification failed; refusing to emit task as unique: {error}"
            )
        })?;
        check_mount_prompt(&core, &prompt)?;
        for essential in recipe_essentials(&core.recipe) {
            if !prompt.contains(essential.as_str()) {
                return Err(format!(
                    "mosaic prompt omits recipe essential {essential:?}; refusing unique"
                ));
            }
        }
        let ideal = core.ideal();
        let partial_leaks = partial_law_attacks(&core)
            .iter()
            .filter(|(_, answer)| *answer == ideal)
            .count();
        if partial_leaks > 0 {
            return Err(format!(
                "mosaic partial-law gate: {partial_leaks} partial-law reconstruction(s) equal the ideal; refusing leaky issuance"
            ));
        }
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.to_vec(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                // Blue B7 (red3 labelling gap): explicit
                // headline=false on every issued task; absent
                // metadata must never read as admissible.
                // Headline stays pass 0/11, fail 11/11, refused.
                ("headline".into(), "false".into()),
                ("track".into(), "mosaic".into()),
                ("mechanism".into(), core.recipe.mechanism.clone()),
                ("level".into(), options.level.to_string()),
                ("size".into(), n.to_string()),
                ("classes".into(), core.recipe.classes.to_string()),
                (
                    "palette".into(),
                    core.recipe.palette.iter().collect::<String>(),
                ),
                ("phrase".into(), core.recipe.phrase.clone()),
                (
                    "overlay_class".into(),
                    core.recipe.overlay_class.to_string(),
                ),
                ("certificate".into(), core.certificate.clone()),
                (
                    "partial_law_audit".into(),
                    format!(
                        "partial-law:attacks={} leaks={}",
                        partial_law_attacks(&core).len(),
                        partial_leaks
                    ),
                ),
            ],
        })
    }

    /// Independent certificate check for the registry: rebuild
    /// the core from seed+params through the generation path,
    /// then verify it through the separate certificate path
    /// (independent implementation, essentials, singleton,
    /// mutations) and confirm the task carries exactly that
    /// ideal and every stated rule. Never trusts `task.unique`.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique {
            return Ok(false);
        }
        let core = self.core(task.seed, &task.params)?;
        if task.ideal != core.ideal() {
            return Ok(false);
        }
        if check_mount_prompt(&core, &task.prompt).is_err() {
            return Ok(false);
        }
        let ideal = core.ideal();
        if partial_law_attacks(&core)
            .iter()
            .any(|(_, answer)| *answer == ideal)
        {
            return Ok(false);
        }
        Ok(verify_core_certificate(&core).is_ok())
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let core = self.core(task.seed, &task.params)?;
        // Strict form: verdict 1 only for the exact ideal text.
        // A trailing/leading newline is content-perfect but not
        // exact (registry contract: systematic mutations of the
        // ideal, including newline padding, must not pass).
        let exact = answer == task.ideal;
        let ideal_tokens: Vec<&str> = task.ideal.split_whitespace().collect();
        let answer_tokens: Vec<&str> = answer.split_whitespace().collect();
        let n = core.recipe.size;
        let well_formed = answer.trim().lines().count() == n
            && answer
                .trim()
                .lines()
                .all(|line| line.split_whitespace().count() == n)
            && answer_tokens.iter().all(|token| token.chars().count() == 2);
        let matching = ideal_tokens
            .iter()
            .zip(answer_tokens.iter())
            .filter(|(a, b)| a == b)
            .count();
        // Extra ink past the grid is content, not free: every
        // answer token beyond the ideal token count cancels
        // one matching cell, so an appended unknown (or
        // configured) token/row/grid costs exactly as many
        // cells as it adds. Tightening only: content never
        // rises versus the plain zip match.
        let extra_tokens = answer_tokens.len().saturating_sub(ideal_tokens.len());
        let content = if ideal_tokens.is_empty() {
            0.0
        } else {
            matching.saturating_sub(extra_tokens) as f64 / ideal_tokens.len() as f64
        };
        // A shape-correct grid still loses form for every
        // token whose colour is outside the task palette or
        // whose glyph is not configured for this task (fully
        // unknown symbols, `.`, pool glyphs the recipe never
        // stated): such a cell is not a well-formed cell of
        // this task, however tidy the grid outline. A
        // configured colour+glyph combination that merely
        // does not occur in the ideal keeps full form and
        // pays only its content cell.
        let configured = configured_glyphs(&core);
        let invalid_tokens = answer_tokens
            .iter()
            .filter(|token| {
                let mut chars = token.chars();
                match (chars.next(), chars.next(), chars.next()) {
                    (Some(colour), Some(glyph), None) => {
                        !core.recipe.palette.contains(&colour) || !configured.contains(&glyph)
                    }
                    _ => true,
                }
            })
            .count();
        let form = if exact {
            1.0
        } else if well_formed {
            0.99 * (1.0 - invalid_tokens as f64 / answer_tokens.len() as f64)
        } else {
            content.min(0.5)
        };
        let classification = if exact {
            "exact"
        } else if !well_formed {
            "malformed_grid"
        } else if content >= 0.9 {
            "near_miss_cells"
        } else {
            "wrong_grid"
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: content,
            form_score: form,
            classification: classification.to_string(),
            decoded_answer: None,
        })
    }
}

/// Generate a batch with the anti-stereotypy invariant
/// enforced: distinct grids, distinct canonical grids (no
/// renamed/rotated near-duplicates), and (under
/// `mechanism=auto`) no
/// mechanism may exceed one third of the batch. Duplicate or
/// dominating candidates advance the seed deterministically;
/// exhaustion is a loud error, never a stereotyped batch.
pub fn generate_diverse_batch(
    seed_start: u64,
    count: usize,
    params: &ExtensionParams,
) -> Result<(Vec<ExtensionTask>, DiversityMetrics), String> {
    if count == 0 {
        return Err("batch count must be at least 1".into());
    }
    let options = Options::parse(params)?;
    let mechanism_cap = if options.mechanism == "auto" {
        (count / 3).max(2)
    } else {
        count
    };
    // Checked reserve (same class as battery count fuzz
    // 2026-12-23): with_capacity(huge count) aborted instead of
    // erroring; unallocatable counts are a loud error.
    let mut tasks: Vec<ExtensionTask> = Vec::new();
    tasks
        .try_reserve_exact(count)
        .map_err(|e| format!("batch count {count} cannot be allocated: {e}"))?;
    let mut seen: HashSet<String> = HashSet::new();
    let mut seen_canonical: HashSet<String> = HashSet::new();
    let mut mechanism_counts: BTreeMap<String, usize> = BTreeMap::new();
    let max_attempts = count.saturating_mul(64).max(256);
    for attempt in 0..max_attempts {
        if tasks.len() >= count {
            break;
        }
        // wrapping: seed_start near u64::MAX must not panic;
        // wrapped seeds are deduplicated by the seen sets below.
        let seed = seed_start.wrapping_add(attempt as u64);
        let task = Mosaic.generate(seed, params)?;
        let mechanism = task.meta("mechanism").unwrap_or("").to_string();
        if mechanism_counts.get(&mechanism).copied().unwrap_or(0) >= mechanism_cap {
            continue;
        }
        if !seen.insert(task.ideal.clone()) {
            continue;
        }
        if !seen_canonical.insert(canonical_grid_fingerprint(&task.ideal)) {
            continue;
        }
        *mechanism_counts.entry(mechanism).or_insert(0) += 1;
        tasks.push(task);
    }
    if tasks.len() < count {
        return Err(format!(
            "anti-stereotypy batch exhaustion: only {} of {count} distinct, non-dominating tasks found in {max_attempts} candidate seeds from {seed_start}; vary level/size/mechanism",
            tasks.len()
        ));
    }
    let metrics = diversity_metrics(&tasks);
    Ok((tasks, metrics))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn diverse_batch_huge_count_is_loud_error_not_abort() {
        // Same allocation class as the battery count fuzz
        // 2026-12-23: with_capacity(huge) aborted the process.
        let err = generate_diverse_batch(1, usize::MAX, &params(&[])).unwrap_err();
        assert!(err.contains("cannot be allocated"), "{err}");
    }

    #[test]
    fn forged_recipe_is_typed_error_never_panic() {
        // Team4 safety fuzz 2026-12-24: base_layer / reconstruct /
        // satisfies / describe_recipe panicked (index, div-by-zero,
        // overflow) on forged pub-field recipes, and huge
        // coefficients overflow-panicked even when validate_recipe
        // accepted the recipe (independent_grid included).
        fn recipe(payload: Payload, classes: usize) -> Recipe {
            Recipe {
                mechanism: "forged".into(),
                size: 4,
                level: 1,
                classes,
                palette: vec!['R', 'B'],
                colour_a: 1,
                colour_b: 1,
                phrase: "abc".into(),
                overlay_class: 0,
                payload,
            }
        }
        let m = usize::MAX;
        let malformed = [
            recipe(
                Payload::Tiling {
                    motif: vec![],
                    glyphs: vec!['#'],
                    off_r: 0,
                    off_c: 0,
                    flip_alternate: false,
                },
                1,
            ),
            recipe(
                Payload::Tiling {
                    motif: vec![vec![0, 1], vec![0]],
                    glyphs: vec!['#', '+'],
                    off_r: 0,
                    off_c: 0,
                    flip_alternate: true,
                },
                2,
            ),
            recipe(
                Payload::Symmetry {
                    glyphs: vec![],
                    a: 1,
                    b: 1,
                    d: 0,
                },
                0,
            ),
            recipe(
                Payload::Path {
                    bg_glyphs: vec![],
                    bg_a: 1,
                    bg_b: 1,
                    threads: vec![],
                },
                0,
            ),
            recipe(
                Payload::Path {
                    bg_glyphs: vec!['.'],
                    bg_a: 0,
                    bg_b: 0,
                    threads: vec![(0, 0, "E".into(), "".into())],
                },
                2,
            ),
            recipe(Payload::Region { seeds: vec![] }, 0),
            recipe(
                Payload::WordWeave {
                    words: vec![],
                    shift_a: 1,
                    shift_b: 0,
                    sep_glyphs: vec!['#'],
                    sep_every: 2,
                    sep_offset: 0,
                },
                2,
            ),
            recipe(
                Payload::WordWeave {
                    words: vec!["abc".into()],
                    shift_a: 1,
                    shift_b: 0,
                    sep_glyphs: vec![],
                    sep_every: 0,
                    sep_offset: 0,
                },
                2,
            ),
            recipe(
                Payload::Stamp {
                    bitmap: vec!["###".into(), "#".into()],
                    spacing: 3,
                    off_r: 0,
                    off_c: 0,
                    glyph_on: ['#', '+'],
                    glyph_off: ['.', ','],
                },
                4,
            ),
            recipe(
                Payload::Arithmetic {
                    glyphs: vec!['#'],
                    coeff: [1; 6],
                    modulus: 0,
                },
                1,
            ),
            recipe(
                Payload::Nested {
                    glyphs: vec![],
                    twist: 2,
                },
                0,
            ),
        ];
        for bad in &malformed {
            assert!(validate_recipe(bad).is_err());
            assert!(try_base_layer(bad).is_err());
            assert!(try_reconstruct(bad).is_err());
            assert!(try_describe_recipe(bad).is_err());
            assert!(independent_grid(bad).is_err());
            assert!(!satisfies(bad, &[]));
        }
        // Recipe-level forgeries on a well-formed payload.
        let mut bad = recipe(
            Payload::Symmetry {
                glyphs: vec!['#', '+'],
                a: 1,
                b: 1,
                d: 0,
            },
            2,
        );
        bad.palette = vec![];
        assert!(try_reconstruct(&bad).is_err() && !satisfies(&bad, &[]));
        bad.palette = vec!['R', 'B'];
        bad.phrase = "   ".into();
        assert!(try_reconstruct(&bad).is_err() && !satisfies(&bad, &[]));
        bad.phrase = "abc".into();
        bad.size = MAX_SIZE + 1;
        assert!(try_reconstruct(&bad).is_err() && !satisfies(&bad, &[]));

        // Huge coefficients: validate_recipe accepts, so every
        // path must compute exactly (modular reduction), and the
        // two implementations must still agree cell for cell.
        let huge = [
            recipe(
                Payload::Symmetry {
                    glyphs: vec!['#', '+'],
                    a: m,
                    b: m,
                    d: m,
                },
                2,
            ),
            recipe(
                Payload::Tiling {
                    motif: vec![vec![0, 1], vec![1, 0]],
                    glyphs: vec!['#', '+'],
                    off_r: m,
                    off_c: m,
                    flip_alternate: true,
                },
                2,
            ),
            recipe(
                Payload::Path {
                    bg_glyphs: vec!['.', ','],
                    bg_a: m,
                    bg_b: m,
                    threads: vec![],
                },
                2,
            ),
            recipe(
                Payload::WordWeave {
                    words: vec!["abc".into()],
                    shift_a: m,
                    shift_b: m,
                    sep_glyphs: vec!['#'],
                    sep_every: 2,
                    sep_offset: m,
                },
                2,
            ),
            recipe(
                Payload::Stamp {
                    bitmap: vec!["#.".into(), ".#".into()],
                    spacing: 3,
                    off_r: m,
                    off_c: m,
                    glyph_on: ['#', '+'],
                    glyph_off: ['.', ','],
                },
                4,
            ),
            recipe(
                Payload::Arithmetic {
                    glyphs: vec!['#', '+'],
                    coeff: [m; 6],
                    modulus: 2,
                },
                2,
            ),
            recipe(
                Payload::Nested {
                    glyphs: vec!['#', '+'],
                    twist: m,
                },
                2,
            ),
        ];
        for good in &huge {
            assert!(validate_recipe(good).is_ok(), "{:?}", good.payload);
            let grid = try_reconstruct(good).unwrap();
            assert_eq!(grid, independent_grid(good).unwrap());
            assert_eq!(grid, reconstruct(good));
            assert!(satisfies(good, &grid));
            assert!(!try_describe_recipe(good).unwrap().is_empty());
            assert_eq!(try_base_layer(good).unwrap().len(), good.size);
        }
        // Huge colour law on a well-formed payload.
        let mut good = recipe(
            Payload::Symmetry {
                glyphs: vec!['#', '+'],
                a: 1,
                b: 1,
                d: 0,
            },
            2,
        );
        good.colour_a = m;
        good.colour_b = m;
        assert_eq!(
            try_reconstruct(&good).unwrap(),
            independent_grid(&good).unwrap()
        );
    }

    #[test]
    #[should_panic(expected = "malformed recipe")]
    fn reconstruct_wrapper_panics_loudly_on_forged_recipe() {
        let bad = Recipe {
            mechanism: "forged".into(),
            size: 4,
            level: 1,
            classes: 0,
            palette: vec!['R'],
            colour_a: 1,
            colour_b: 1,
            phrase: "abc".into(),
            overlay_class: 0,
            payload: Payload::Region { seeds: vec![] },
        };
        let _ = reconstruct(&bad);
    }

    /// AUDIT ONLY (tests): exact cellwise singleton check.
    /// For every cell, the stated recipe allows exactly one
    /// token; flipping any single cell breaks satisfaction.
    /// Generation itself never searches.
    fn audit_exact_unique(core: &CoreTask) {
        assert_eq!(reconstruct(&core.recipe), core.grid);
        assert!(satisfies(&core.recipe, &core.grid));
        let n = core.recipe.size;
        for r in 0..n {
            for c in 0..n {
                let mut mutated = core.grid.clone();
                mutated[r][c] = if mutated[r][c] == "R+" {
                    "G#".to_string()
                } else {
                    "R+".to_string()
                };
                assert!(
                    !satisfies(&core.recipe, &mutated),
                    "single-cell mutation at ({r},{c}) still satisfies {}",
                    core.recipe.mechanism
                );
            }
        }
    }

    #[test]
    fn ideal_passes_and_mutations_fail_every_mechanism() {
        for mechanism in mechanism_ids() {
            for seed in [1u64, 7, 42] {
                let task = Mosaic
                    .generate(seed, &params(&[("level", "10"), ("mechanism", mechanism)]))
                    .unwrap();
                assert!(task.unique, "{mechanism}");
                assert_eq!(task.meta("mechanism"), Some(mechanism));
                let score = Mosaic.score(&task, &task.ideal).unwrap();
                assert_eq!(score.verdict, 1.0, "{mechanism} seed {seed}");
                assert_eq!(score.content_score, 1.0);
                // Appended junk and a flipped first token fail.
                let appended = format!("{}!", task.ideal);
                assert_eq!(Mosaic.score(&task, &appended).unwrap().verdict, 0.0);
                let mut tokens: Vec<&str> = task.ideal.split_whitespace().collect();
                tokens[0] = if tokens[0] == "R+" { "G#" } else { "R+" };
                let size: usize = task.meta("size").unwrap().parse().unwrap();
                let mutated = tokens
                    .chunks(size)
                    .map(|row| row.join(" "))
                    .collect::<Vec<_>>()
                    .join("\n");
                let mutated_score = Mosaic.score(&task, &mutated).unwrap();
                assert_eq!(mutated_score.verdict, 0.0, "{mechanism}");
                assert!(mutated_score.content_score < 1.0);
            }
        }
    }

    #[test]
    fn forced_reconstruction_audit_agrees() {
        let registry = MechanismRegistry::with_builtins();
        for mechanism in registry.ids() {
            for seed in [3u64, 19] {
                let core = registry
                    .generate(
                        seed,
                        mechanism,
                        CoreSpec {
                            size: 11,
                            level: 10,
                        },
                    )
                    .unwrap();
                audit_exact_unique(&core);
                assert!(core.certificate.contains("forced-reconstruction"));
            }
        }
    }

    #[test]
    fn grid_interweaves_symbols_letters_words_shapes_colours_text() {
        for mechanism in mechanism_ids() {
            let task = Mosaic
                .generate(5, &params(&[("level", "12"), ("mechanism", mechanism)]))
                .unwrap();
            let glyphs: HashSet<char> = task
                .ideal
                .split_whitespace()
                .filter_map(|token| token.chars().nth(1))
                .collect();
            let has = |pool: &[char]| glyphs.iter().any(|g| pool.contains(g));
            assert!(has(&SYMBOLS), "{mechanism}: no symbol in {glyphs:?}");
            assert!(has(&SHAPES), "{mechanism}: no shape in {glyphs:?}");
            assert!(
                glyphs.iter().any(|g| g.is_ascii_alphabetic()),
                "{mechanism}: no Latin in {glyphs:?}"
            );
            assert!(has(&ARABIC), "{mechanism}: no Arabic in {glyphs:?}");
            let colours: HashSet<char> = task
                .ideal
                .split_whitespace()
                .filter_map(|token| token.chars().next())
                .collect();
            assert!(colours.len() >= 3, "{mechanism}: colours {colours:?}");
            assert!(task.prompt.contains("WEAVE LAW"), "{mechanism}");
            assert!(task.prompt.contains("COLOUR LAW"), "{mechanism}");
            assert!(
                task.prompt.contains(task.meta("phrase").unwrap()),
                "{mechanism}: phrase not stated"
            );
        }
    }

    #[test]
    fn mechanisms_have_distinct_distributions() {
        // Structural signature per mechanism, averaged over
        // seeds: sorted class shares plus adjacency and
        // symmetry rates. Every pair must differ materially:
        // mechanisms are different distributions, not one
        // pattern renamed.
        let registry = MechanismRegistry::with_builtins();
        let mut signatures: Vec<(&str, Vec<f64>)> = Vec::new();
        for mechanism in registry.ids() {
            let mut signature = vec![0f64; 15];
            for seed in 0..16u64 {
                let core = registry
                    .generate(
                        seed,
                        mechanism,
                        CoreSpec {
                            size: 13,
                            level: 10,
                        },
                    )
                    .unwrap();
                let base = base_layer(&core.recipe);
                let n = 13usize;
                let cells = (n * n) as f64;
                let mut counts = [0usize; 10];
                for row in &base {
                    for (_, class) in row {
                        counts[(*class).min(9)] += 1;
                    }
                }
                let mut shares: Vec<f64> =
                    counts.iter().map(|count| *count as f64 / cells).collect();
                shares.sort_by(|a, b| b.partial_cmp(a).unwrap());
                let class = |r: usize, c: usize| base[r][c].1;
                let mut right_same = 0usize;
                let mut down_same = 0usize;
                let mut reflect_same = 0usize;
                let mut rotate_same = 0usize;
                for r in 0..n {
                    for c in 0..n {
                        if c + 1 < n && class(r, c) == class(r, c + 1) {
                            right_same += 1;
                        }
                        if r + 1 < n && class(r, c) == class(r + 1, c) {
                            down_same += 1;
                        }
                        if class(r, c) == class(r, n - 1 - c) {
                            reflect_same += 1;
                        }
                        if class(r, c) == class(n - 1 - c, r) {
                            rotate_same += 1;
                        }
                    }
                }
                let features: Vec<f64> = shares
                    .into_iter()
                    .chain([
                        right_same as f64 / (n * (n - 1)) as f64,
                        down_same as f64 / (n * (n - 1)) as f64,
                        reflect_same as f64 / cells,
                        rotate_same as f64 / cells,
                        counts.iter().filter(|count| **count > 0).count() as f64 / 10.0,
                    ])
                    .collect();
                for (slot, feature) in signature.iter_mut().zip(features.iter()) {
                    *slot += feature / 16.0;
                }
            }
            signatures.push((mechanism, signature));
        }
        let mut min_distance = f64::MAX;
        let mut min_pair = ("", "");
        for i in 0..signatures.len() {
            for j in i + 1..signatures.len() {
                let distance: f64 = signatures[i]
                    .1
                    .iter()
                    .zip(signatures[j].1.iter())
                    .map(|(a, b)| (a - b).abs())
                    .sum();
                if distance < min_distance {
                    min_distance = distance;
                    min_pair = (signatures[i].0, signatures[j].0);
                }
                assert!(
                    distance > 0.10,
                    "{} vs {} distribution distance {distance}",
                    signatures[i].0,
                    signatures[j].0
                );
            }
        }
        eprintln!(
            "mechanism distribution min pairwise distance {min_distance:.4} ({} vs {})",
            min_pair.0, min_pair.1
        );
    }

    #[test]
    fn anti_stereotypy_across_seeds_and_mechanisms() {
        let tasks: Vec<ExtensionTask> = (0..64u64)
            .map(|seed| Mosaic.generate(seed, &params(&[("level", "10")])).unwrap())
            .collect();
        let metrics = diversity_metrics(&tasks);
        assert_eq!(metrics.distinct_grids, 64, "{metrics:?}");
        assert_eq!(metrics.distinct_prompts, 64, "{metrics:?}");
        assert!(
            metrics.mechanism_counts.len() >= 6,
            "mechanisms present: {:?}",
            metrics.mechanism_counts
        );
        assert!(metrics.dominant_mechanism_share_milli <= 400, "{metrics:?}");
        assert!(metrics.dominant_glyph_share_milli <= 400, "{metrics:?}");
        assert!(metrics.dominant_row_share_milli <= 200, "{metrics:?}");
        assert!(metrics.glyph_entropy_milli >= 2500, "{metrics:?}");
        assert!(metrics.mechanism_entropy_milli >= 2000, "{metrics:?}");
        assert!(metrics.mean_pairwise_hamming_milli >= 500, "{metrics:?}");
        assert!(metrics.stereotypy_index_milli <= 400, "{metrics:?}");
    }

    #[test]
    fn diverse_batch_enforces_no_dominant_mechanism() {
        let (tasks, metrics) =
            generate_diverse_batch(1000, 24, &params(&[("level", "10")])).unwrap();
        assert_eq!(tasks.len(), 24);
        assert_eq!(metrics.distinct_grids, 24);
        assert!(metrics.dominant_mechanism_share_milli <= 334, "{metrics:?}");
        assert!(generate_diverse_batch(0, 0, &params(&[])).is_err());
    }

    #[test]
    fn shortcut_baselines_all_fail() {
        for mechanism in mechanism_ids() {
            for seed in [2u64, 11] {
                let task = Mosaic
                    .generate(seed, &params(&[("level", "10"), ("mechanism", mechanism)]))
                    .unwrap();
                let audit = shortcut_audit(&task).unwrap();
                assert_eq!(audit.len(), 8);
                for baseline in &audit {
                    assert_eq!(
                        baseline.verdict, 0.0,
                        "{mechanism} seed {seed}: shortcut {} passed",
                        baseline.name
                    );
                    assert!(
                        baseline.content_score < 0.9,
                        "{mechanism} seed {seed}: shortcut {} content {}",
                        baseline.name,
                        baseline.content_score
                    );
                }
            }
        }
    }

    #[test]
    fn mounts_stand_on_the_same_core() {
        let spec = CoreSpec {
            size: 11,
            level: 10,
        };
        for mechanism in mechanism_ids() {
            let core = MechanismRegistry::with_builtins()
                .generate(9, mechanism, spec)
                .unwrap();
            // Noise mount: corrupted copy shown, ideal is the
            // exact core grid, uniqueness inherited.
            let noise = NoiseMount { rate_milli: 300 }.mount(&core).unwrap();
            assert!(noise.unique);
            assert_eq!(noise.ideal, core.ideal());
            assert!(noise.prompt.contains("??"), "{mechanism}");
            assert!(noise.prompt.contains("NOISE TASK"));
            // Relational mount: derived counts are true of the
            // ideal and the ideal is the core grid.
            let relational = RelationalMount.mount(&core).unwrap();
            assert!(relational.unique);
            assert_eq!(relational.ideal, core.ideal());
            assert!(relational.prompt.contains("appears exactly"));
            // Glyph/word mount: phrase recovered with the grid.
            let glyph_word = GlyphWordMount.mount(&core).unwrap();
            assert!(glyph_word.unique);
            assert!(glyph_word
                .ideal
                .ends_with(&format!("PHRASE {}", core.recipe.phrase)));
            assert!(glyph_word.prompt.contains("??"));
            for mounted in [&noise, &relational, &glyph_word] {
                assert_eq!(mounted.mechanism, mechanism);
                assert!(mounted.certificate.contains("forced-reconstruction"));
            }
        }
        // One-call mounting across tracks/mechanisms.
        for mount in ["noise", "relational", "glyph-word"] {
            let mounted = mount_problem(mount, 4, "auto", spec).unwrap();
            assert_eq!(mounted.mount, mount);
            assert!(mounted.unique);
        }
        assert!(mount_problem("bogus", 4, "auto", spec).is_err());
        assert!(NoiseMount { rate_milli: 950 }
            .mount(
                &MechanismRegistry::with_builtins()
                    .generate(1, "tiling-motif", spec)
                    .unwrap()
            )
            .is_err());
    }

    #[test]
    fn manual_and_auto_params_and_loud_infeasibility() {
        // Auto: level only.
        let auto = Mosaic.generate(3, &params(&[("level", "6")])).unwrap();
        assert_eq!(auto.meta("size"), Some("10"));
        // Manual mechanism + size.
        let manual = Mosaic
            .generate(
                3,
                &params(&[
                    ("level", "6"),
                    ("mechanism", "nested-frame"),
                    ("size", "15"),
                ]),
            )
            .unwrap();
        assert_eq!(manual.meta("mechanism"), Some("nested-frame"));
        assert_eq!(manual.meta("size"), Some("15"));
        // Defaults work (registry probes use empty params).
        assert!(Mosaic.generate(3, &params(&[])).is_ok());
        // Loud infeasibility, never silent clamping.
        assert!(Mosaic
            .generate(3, &params(&[("mechanism", "glyph-stamp"), ("size", "6")]))
            .is_err());
        assert!(Mosaic.generate(3, &params(&[("size", "4")])).is_err());
        assert!(Mosaic.generate(3, &params(&[("size", "65")])).is_err());
        assert!(Mosaic.generate(3, &params(&[("level", "1000")])).is_err());
        assert!(Mosaic
            .generate(3, &params(&[("mechanism", "single-anchor")]))
            .is_err());
        assert!(Mosaic.generate(3, &params(&[("bogus", "1")])).is_err());
        // High level with pinned size stays feasible.
        assert!(Mosaic
            .generate(3, &params(&[("level", "60"), ("size", "21")]))
            .is_ok());
    }

    #[test]
    fn registry_contract_and_determinism() {
        let mut registry = Registry::new();
        registry.register(Box::new(Mosaic)).unwrap();
        let report = registry.validate("mosaic", 200, 8).unwrap();
        assert!(report.valid, "{:?}", report.violations);
        let a = Mosaic.generate(77, &params(&[])).unwrap();
        let b = Mosaic.generate(77, &params(&[])).unwrap();
        assert_eq!(a.prompt, b.prompt);
        assert_eq!(a.ideal, b.ideal);
        let c = Mosaic.generate(78, &params(&[])).unwrap();
        assert_ne!(a.ideal, c.ideal);
    }

    #[test]
    fn mechanism_registry_rejects_duplicates_and_unknown() {
        let mut registry = MechanismRegistry::new();
        registry.register(Box::new(TilingMotif)).unwrap();
        assert!(registry.register(Box::new(TilingMotif)).is_err());
        assert_eq!(MechanismRegistry::with_builtins().ids().len(), 8);
        assert!(MechanismRegistry::with_builtins()
            .generate(1, "nope", CoreSpec { size: 11, level: 8 })
            .is_err());
        // Every mechanism states minimal assumptions.
        let registry = MechanismRegistry::with_builtins();
        for id in registry.ids() {
            let mechanism = registry.get(id).unwrap();
            assert!(!mechanism.assumptions().is_empty(), "{id}");
            assert!(!mechanism.description().is_empty(), "{id}");
        }
    }

    #[test]
    fn exhaustive_all_mechanisms_many_seeds_levels() {
        // 8 mechanisms x 40 seeds, levels cycling 0..20:
        // ideal passes, single-token mutation fails, every
        // grid interweaves all categories, all grids distinct
        // within a mechanism.
        let levels = [0usize, 4, 8, 12, 20];
        let mut checked = 0usize;
        for mechanism in mechanism_ids() {
            let mut ideals = HashSet::new();
            for seed in 0..40u64 {
                let level = levels[(seed as usize) % levels.len()];
                let task = Mosaic
                    .generate(
                        seed,
                        &params(&[("level", &level.to_string()), ("mechanism", mechanism)]),
                    )
                    .unwrap();
                assert!(task.unique, "{mechanism} seed {seed} level {level}");
                assert_eq!(
                    Mosaic.score(&task, &task.ideal).unwrap().verdict,
                    1.0,
                    "{mechanism} seed {seed} level {level}"
                );
                let mut tokens: Vec<&str> = task.ideal.split_whitespace().collect();
                let mid = tokens.len() / 2;
                tokens[mid] = if tokens[mid] == "R+" { "G#" } else { "R+" };
                let size: usize = task.meta("size").unwrap().parse().unwrap();
                let mutated = tokens
                    .chunks(size)
                    .map(|row| row.join(" "))
                    .collect::<Vec<_>>()
                    .join("\n");
                assert_eq!(
                    Mosaic.score(&task, &mutated).unwrap().verdict,
                    0.0,
                    "{mechanism} seed {seed} level {level}"
                );
                let glyphs: HashSet<char> = task
                    .ideal
                    .split_whitespace()
                    .filter_map(|token| token.chars().nth(1))
                    .collect();
                assert!(
                    glyphs.iter().any(|g| SYMBOLS.contains(g)),
                    "{mechanism} seed {seed} level {level}: no symbol"
                );
                assert!(
                    glyphs.iter().any(|g| SHAPES.contains(g)),
                    "{mechanism} seed {seed} level {level}: no shape"
                );
                assert!(
                    glyphs.iter().any(|g| g.is_ascii_alphabetic()),
                    "{mechanism} seed {seed} level {level}: no Latin"
                );
                assert!(
                    glyphs.iter().any(|g| ARABIC.contains(g)),
                    "{mechanism} seed {seed} level {level}: no Arabic"
                );
                ideals.insert(task.ideal.clone());
                checked += 1;
            }
            assert_eq!(ideals.len(), 40, "{mechanism}: duplicate grids");
        }
        assert_eq!(checked, 320);
    }

    #[test]
    fn uniqueness_audit_small_every_mechanism() {
        // Exact audit at each mechanism's minimum size:
        // 8 mechanisms x 8 seeds, every single-cell mutation
        // of every grid breaks satisfaction.
        let registry = MechanismRegistry::with_builtins();
        let mut audited = 0usize;
        for id in registry.ids() {
            let mechanism = registry.get(id).unwrap();
            for seed in 0..8u64 {
                let core = mechanism
                    .build(
                        seed,
                        CoreSpec {
                            size: mechanism.min_size(),
                            level: 6,
                        },
                    )
                    .unwrap();
                audit_exact_unique(&core);
                audited += 1;
            }
        }
        assert_eq!(audited, 64);
    }

    #[test]
    fn shortcut_audit_many_tasks() {
        // 8 mechanisms x 10 seeds x 8 baselines = 640
        // shortcut attempts; none may pass.
        let mut attempts = 0usize;
        let mut max_content = 0f64;
        for mechanism in mechanism_ids() {
            for seed in 0..10u64 {
                let task = Mosaic
                    .generate(seed, &params(&[("level", "12"), ("mechanism", mechanism)]))
                    .unwrap();
                for baseline in shortcut_audit(&task).unwrap() {
                    assert_eq!(
                        baseline.verdict, 0.0,
                        "{mechanism} seed {seed} shortcut {}",
                        baseline.name
                    );
                    max_content = max_content.max(baseline.content_score);
                    attempts += 1;
                }
            }
        }
        assert_eq!(attempts, 640);
        assert!(max_content < 0.9, "max shortcut content {max_content}");
        eprintln!("shortcut audit: {attempts} attempts, max content {max_content:.4}");
    }

    #[test]
    fn unpredictability_256_auto_seeds() {
        let tasks: Vec<ExtensionTask> = (0..256u64)
            .map(|seed| Mosaic.generate(seed, &params(&[("level", "10")])).unwrap())
            .collect();
        let metrics = diversity_metrics(&tasks);
        eprintln!("256 auto seeds metrics: {metrics:?}");
        assert_eq!(metrics.distinct_grids, 256);
        assert_eq!(metrics.distinct_prompts, 256);
        assert_eq!(metrics.mechanism_counts.len(), 8, "{metrics:?}");
        for (mechanism, count) in &metrics.mechanism_counts {
            assert!(*count >= 16, "{mechanism} count {count}");
        }
        assert!(metrics.dominant_mechanism_share_milli <= 250, "{metrics:?}");
        assert!(metrics.dominant_glyph_share_milli <= 300, "{metrics:?}");
        assert!(metrics.dominant_row_share_milli <= 100, "{metrics:?}");
        assert!(metrics.mechanism_entropy_milli >= 2600, "{metrics:?}");
        assert!(metrics.glyph_entropy_milli >= 3000, "{metrics:?}");
        assert!(metrics.mean_pairwise_hamming_milli >= 600, "{metrics:?}");
        assert!(metrics.stereotypy_index_milli <= 300, "{metrics:?}");
    }

    #[test]
    fn stereotypy_per_mechanism_across_seeds() {
        for mechanism in mechanism_ids() {
            let tasks: Vec<ExtensionTask> = (0..32u64)
                .map(|seed| {
                    Mosaic
                        .generate(seed, &params(&[("level", "10"), ("mechanism", mechanism)]))
                        .unwrap()
                })
                .collect();
            let metrics = diversity_metrics(&tasks);
            eprintln!("{mechanism} 32 seeds: {metrics:?}");
            assert_eq!(metrics.distinct_grids, 32, "{mechanism}");
            assert_eq!(metrics.distinct_prompts, 32, "{mechanism}");
            assert!(
                metrics.dominant_glyph_share_milli <= 450,
                "{mechanism} {metrics:?}"
            );
            assert!(
                metrics.dominant_row_share_milli <= 300,
                "{mechanism} {metrics:?}"
            );
            assert!(
                metrics.mean_pairwise_hamming_milli >= 500,
                "{mechanism} {metrics:?}"
            );
        }
    }

    #[test]
    fn mounts_exhaustive_all_mechanisms() {
        // 8 mechanisms x 3 mounts x 8 seeds = 192 mounted
        // problems, all unique, all standing on the core grid.
        let spec = CoreSpec {
            size: 11,
            level: 10,
        };
        let registry = MechanismRegistry::with_builtins();
        let mut mounted_count = 0usize;
        for mechanism in registry.ids() {
            for seed in 0..8u64 {
                let core = registry.generate(seed, mechanism, spec).unwrap();
                let mounts: Vec<MountedTask> = vec![
                    NoiseMount { rate_milli: 250 }.mount(&core).unwrap(),
                    RelationalMount.mount(&core).unwrap(),
                    GlyphWordMount.mount(&core).unwrap(),
                ];
                for mounted in &mounts {
                    assert!(mounted.unique, "{mechanism} {}", mounted.mount);
                    assert_eq!(mounted.mechanism, mechanism);
                    assert!(mounted.prompt.contains("WEAVE LAW"));
                    assert!(mounted.prompt.contains("COLOUR LAW"));
                    assert!(mounted.certificate.contains("forced-reconstruction"));
                    mounted_count += 1;
                }
                assert_eq!(mounts[0].ideal, core.ideal());
                assert_eq!(mounts[1].ideal, core.ideal());
                assert!(mounts[2]
                    .ideal
                    .starts_with(&format!("{}\nPHRASE ", core.ideal())));
            }
        }
        assert_eq!(mounted_count, 192);
    }

    #[test]
    fn low_level_auto_never_fails_spuriously() {
        for seed in 0..32u64 {
            let task = Mosaic.generate(seed, &params(&[("level", "0")])).unwrap();
            assert_eq!(Mosaic.score(&task, &task.ideal).unwrap().verdict, 1.0);
        }
    }
    #[test]
    fn certificate_property_many_seeds_levels_mechanisms() {
        // Deterministic fuzz-like sweep: 8 mechanisms x 24 seeds,
        // levels/sizes cycling. Every core must carry a verified
        // certificate with full singleton coverage, mutation
        // rejection, stated essentials and determinism; rebuild
        // from the same seed must be byte-identical.
        let registry = MechanismRegistry::with_builtins();
        let levels = [0usize, 3, 8, 15, 30, 60];
        let sizes = [9usize, 11, 13, 17, 21];
        let mut checked = 0usize;
        let mut exhaustive = 0usize;
        let mut sampled = 0usize;
        for mechanism in registry.ids() {
            for seed in 0..24u64 {
                let spec = CoreSpec {
                    size: sizes[(seed as usize) % sizes.len()],
                    level: levels[(seed as usize) % levels.len()],
                };
                let core = registry.generate(seed * 31 + 7, mechanism, spec).unwrap();
                let report = verify_core_certificate(&core).unwrap();
                assert_eq!(report.cells_checked, spec.size * spec.size);
                assert_eq!(report.singleton_cells, report.cells_checked);
                assert!(report.mutations_rejected >= 27, "{report:?}");
                assert!(report.essentials_checked >= 10, "{report:?}");
                assert!(report.deterministic && report.independent_agrees);
                if spec.size <= 16 {
                    assert_eq!(report.mutation_mode, "exhaustive");
                    assert_eq!(
                        report.mutations_rejected,
                        3 * spec.size * spec.size,
                        "{mechanism} seed {seed}"
                    );
                    exhaustive += 1;
                } else {
                    assert_eq!(report.mutation_mode, "sampled");
                    sampled += 1;
                }
                assert!(core
                    .certificate
                    .contains("independent certificate verified"));
                assert!(!core.rules.join("\n").contains("off_r"));
                // Determinism across rebuilds.
                let again = registry.generate(seed * 31 + 7, mechanism, spec).unwrap();
                assert_eq!(core.recipe, again.recipe);
                assert_eq!(core.grid, again.grid);
                assert_eq!(core.rules, again.rules);
                checked += 1;
            }
        }
        assert_eq!(checked, 192);
        assert!(exhaustive > 0 && sampled > 0);
    }

    #[test]
    fn certificate_rejects_tampering_and_malformed_recipes() {
        let registry = MechanismRegistry::with_builtins();
        for mechanism in registry.ids() {
            let core = registry
                .generate(
                    5,
                    mechanism,
                    CoreSpec {
                        size: 11,
                        level: 10,
                    },
                )
                .unwrap();
            assert!(verify_core_certificate(&core).is_ok(), "{mechanism}");
            // Tampered ideal cell.
            let mut tampered = core.clone();
            tampered.grid[0][0] = if tampered.grid[0][0] == "R+" {
                "G#".into()
            } else {
                "R+".into()
            };
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} grid"
            );
            // Rule essential removed (phrase erased from rules).
            let mut tampered = core.clone();
            for rule in &mut tampered.rules {
                *rule = rule.replace(&core.recipe.phrase, "redacted");
            }
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} rules"
            );
            // Recipe changed without regenerating grid/rules.
            let mut tampered = core.clone();
            tampered.recipe.colour_a += 1;
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} recipe"
            );
            // Malformed recipes: loud error, never panic.
            let mut tampered = core.clone();
            tampered.recipe.palette.clear();
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} palette"
            );
            let mut tampered = core.clone();
            tampered.recipe.phrase = "   ".into();
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} phrase"
            );
            let mut tampered = core.clone();
            tampered.recipe.overlay_class = 999;
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} overlay"
            );
            let mut tampered = core.clone();
            tampered.recipe.classes += 1;
            assert!(
                verify_core_certificate(&tampered).is_err(),
                "{mechanism} classes"
            );
            // Mounts refuse an unverified core instead of
            // inheriting unique:true on trust.
            let mut tampered = core.clone();
            tampered.grid[1][1] = if tampered.grid[1][1] == "R+" {
                "G#".into()
            } else {
                "R+".into()
            };
            assert!(NoiseMount { rate_milli: 100 }.mount(&tampered).is_err());
            assert!(RelationalMount.mount(&tampered).is_err());
            assert!(GlyphWordMount.mount(&tampered).is_err());
        }
        // Payload-specific malformations.
        let mut core = registry
            .generate(
                5,
                "arithmetic-lattice",
                CoreSpec {
                    size: 11,
                    level: 10,
                },
            )
            .unwrap();
        if let Payload::Arithmetic { modulus, .. } = &mut core.recipe.payload {
            *modulus = 0;
        }
        assert!(verify_core_certificate(&core).is_err());
        let mut core = registry
            .generate(
                5,
                "word-weave",
                CoreSpec {
                    size: 11,
                    level: 10,
                },
            )
            .unwrap();
        if let Payload::WordWeave { sep_every, .. } = &mut core.recipe.payload {
            *sep_every = 0;
        }
        assert!(verify_core_certificate(&core).is_err());
        let mut core = registry
            .generate(
                5,
                "path-thread",
                CoreSpec {
                    size: 11,
                    level: 10,
                },
            )
            .unwrap();
        if let Payload::Path { threads, .. } = &mut core.recipe.payload {
            threads[0].2 = "EEEEEEEEEEEEEEEEEEEE".into();
        }
        assert!(
            verify_core_certificate(&core).is_err(),
            "thread leaving grid"
        );
        let mut core = registry
            .generate(
                5,
                "region-partition",
                CoreSpec {
                    size: 11,
                    level: 10,
                },
            )
            .unwrap();
        if let Payload::Region { seeds } = &mut core.recipe.payload {
            seeds[0].0 = 999;
        }
        assert!(verify_core_certificate(&core).is_err());
        let mut core = registry
            .generate(
                5,
                "tiling-motif",
                CoreSpec {
                    size: 11,
                    level: 10,
                },
            )
            .unwrap();
        if let Payload::Tiling { motif, .. } = &mut core.recipe.payload {
            motif[0].pop();
        }
        assert!(verify_core_certificate(&core).is_err(), "ragged motif");
    }

    #[test]
    fn folded_symmetry_representative_matches_orbit_enumeration() {
        for n in 5..=20usize {
            for r in 0..n {
                for c in 0..n {
                    let fr = r.min(n - 1 - r);
                    let fc = c.min(n - 1 - c);
                    assert_eq!(
                        canonical_orbit(r, c, n),
                        (fr.min(fc), fr.max(fc)),
                        "n {n} cell ({r},{c})"
                    );
                }
            }
        }
    }

    #[test]
    fn canonical_fingerprint_identifies_renaming_and_rotation() {
        let task = Mosaic
            .generate(
                9,
                &params(&[("level", "10"), ("mechanism", "tiling-motif")]),
            )
            .unwrap();
        let base = canonical_grid_fingerprint(&task.ideal);
        assert!(!base.is_empty());
        // Rename colours R<->G and glyphs +<-># everywhere.
        let renamed: String = task
            .ideal
            .chars()
            .map(|ch| match ch {
                'R' => 'G',
                'G' => 'R',
                '+' => '#',
                '#' => '+',
                other => other,
            })
            .collect();
        assert_eq!(canonical_grid_fingerprint(&renamed), base);
        // Rotate the grid 90 degrees.
        let rows: Vec<Vec<&str>> = task
            .ideal
            .lines()
            .map(|line| line.split_whitespace().collect())
            .collect();
        let n = rows.len();
        let rotated = (0..n)
            .map(|r| {
                (0..n)
                    .map(|c| rows[n - 1 - c][r])
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .collect::<Vec<_>>()
            .join("\n");
        assert_eq!(canonical_grid_fingerprint(&rotated), base);
        // A structurally different task (almost surely) differs,
        // and batch metrics expose canonical distinctness.
        let (tasks, metrics) =
            generate_diverse_batch(5000, 24, &params(&[("level", "10")])).unwrap();
        assert_eq!(metrics.distinct_canonical_grids, 24, "{metrics:?}");
        assert_eq!(metrics.canonical_duplicate_tasks, 0);
        assert!(metrics.distinct_canonical_grids <= metrics.distinct_grids);
        let fingerprints: HashSet<String> = tasks
            .iter()
            .map(|t| canonical_grid_fingerprint(&t.ideal))
            .collect();
        assert_eq!(fingerprints.len(), 24);
    }

    #[test]
    fn large_grid_certificate_sampled_mutations_full_singleton() {
        for mechanism in mechanism_ids() {
            let core = MechanismRegistry::with_builtins()
                .generate(
                    3,
                    mechanism,
                    CoreSpec {
                        size: 33,
                        level: 20,
                    },
                )
                .unwrap();
            let report = verify_core_certificate(&core).unwrap();
            assert_eq!(report.singleton_cells, 33 * 33, "{mechanism}");
            assert_eq!(report.mutation_mode, "sampled");
            // Sampled but substantive: at least 64 cells x 3 flips.
            assert!(report.mutations_rejected >= 192, "{mechanism} {report:?}");
        }
    }

    #[test]
    fn extension_certificate_override_never_trusts_unique_flag() {
        let task = Mosaic.generate(13, &params(&[("level", "10")])).unwrap();
        assert!(Mosaic.verify_certificate(&task).unwrap());
        let mut tampered = task.clone();
        tampered.ideal = tampered.ideal.replacen("R", "G", 1);
        if tampered.ideal == task.ideal {
            tampered.ideal.push('!');
        }
        assert!(!Mosaic.verify_certificate(&tampered).unwrap());
        let mut tampered = task.clone();
        tampered.unique = false;
        assert!(!Mosaic.verify_certificate(&tampered).unwrap());
        // Strict form: newline-padded ideal is not exact.
        let padded = format!("{}\n", task.ideal);
        let score = Mosaic.score(&task, &padded).unwrap();
        assert_eq!(score.verdict, 0.0);
        assert_eq!(score.content_score, 1.0);
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // Seed 31, level 8: 11x11 = 121 cells, palette RBPGO.
        let task = Mosaic.generate(31, &params(&[("level", "8")])).unwrap();
        let n: usize = task.meta("size").unwrap().parse().unwrap();
        assert_eq!(n, 11);
        let cells = (n * n) as f64;
        let score = |answer: &str| Mosaic.score(&task, answer).unwrap();
        let exact = score(&task.ideal);
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        // Extra ink past the grid used to be free in content
        // (zip ignored it): one appended token, unknown or
        // configured, now cancels exactly one cell.
        let first_token = task.ideal.split_whitespace().next().unwrap();
        for extra in ["€€", first_token, "R.", ".."] {
            let s = score(&format!("{} {extra}", task.ideal));
            assert_eq!(s.verdict, 0.0, "extra {extra}");
            assert_eq!(s.content_score, (cells - 1.0) / cells, "extra {extra}");
            assert_eq!(s.form_score, 0.5, "extra {extra}");
        }
        // An extra row costs its cells; a duplicated grid
        // costs everything.
        let extra_row = score(&format!("{}\n{}", task.ideal, vec!["€€"; n].join(" ")));
        assert_eq!(extra_row.content_score, (cells - n as f64) / cells);
        let duplicated = score(&format!("{}\n{}", task.ideal, task.ideal));
        assert_eq!((duplicated.verdict, duplicated.content_score), (0.0, 0.0));
        // Replacing a cell with a fully unknown symbol, an
        // unknown glyph on a palette colour, `.`, or an
        // unconfigured colour costs one content cell and
        // loses form; it is not a well-formed cell.
        let tokens: Vec<&str> = task.ideal.split_whitespace().collect();
        let rebuild = |tokens: &[&str]| {
            tokens
                .chunks(n)
                .map(|row| row.join(" "))
                .collect::<Vec<_>>()
                .join("\n")
        };
        for replacement in ["€€", "R€", "R.", "..", "ZZ", "Zt"] {
            let mut mutated = tokens.clone();
            mutated[0] = replacement;
            let s = score(&rebuild(&mutated));
            assert_eq!(s.verdict, 0.0, "replace {replacement}");
            assert_eq!(
                s.content_score,
                (cells - 1.0) / cells,
                "replace {replacement}"
            );
            let expected_form = 0.99 * (1.0 - 1.0 / cells);
            assert!(
                (s.form_score - expected_form).abs() < 1e-12,
                "replace {replacement}: form {} != {expected_form}",
                s.form_score
            );
        }
        // A configured colour+glyph combination absent from
        // the ideal is a content error only: full form.
        let ideal_set: HashSet<&str> = tokens.iter().copied().collect();
        let glyphs: HashSet<char> = tokens.iter().filter_map(|t| t.chars().nth(1)).collect();
        let absent = task
            .meta("palette")
            .unwrap()
            .chars()
            .flat_map(|colour| glyphs.iter().map(move |glyph| format!("{colour}{glyph}")))
            .find(|candidate| !ideal_set.contains(candidate.as_str()))
            .expect("a configured combination absent from the ideal");
        let mut mutated = tokens.clone();
        mutated[0] = &absent;
        let s = score(&rebuild(&mutated));
        assert_eq!(s.verdict, 0.0);
        assert_eq!(s.content_score, (cells - 1.0) / cells);
        assert_eq!(s.form_score, 0.99);
        // A whole grid of unknown symbols: no content, no form.
        let all_unknown = score(&vec![vec!["€€"; n].join(" "); n].join("\n"));
        assert_eq!(
            (
                all_unknown.verdict,
                all_unknown.content_score,
                all_unknown.form_score
            ),
            (0.0, 0.0, 0.0)
        );
        // Empty / whitespace answers score zero, never panic.
        for answer in ["", "  \n\t \n", "€"] {
            let s = score(answer);
            assert_eq!((s.verdict, s.content_score), (0.0, 0.0), "{answer:?}");
        }
        // Corrupt symbol-like parameters are rejected loudly:
        // there is no free symbol configuration in mosaic.
        for bad in [".", " ", "++", "", "€"] {
            for key in ["mechanism", "level", "size"] {
                assert!(
                    Mosaic.generate(1, &params(&[(key, bad)])).is_err(),
                    "{key}={bad:?}"
                );
            }
        }
        // Sweep: exact ideal always clean, one appended
        // unknown token always costs exactly one cell.
        for seed in 0..20u64 {
            let task = Mosaic.generate(seed, &params(&[("level", "8")])).unwrap();
            let size: usize = task.meta("size").unwrap().parse().unwrap();
            let cells = (size * size) as f64;
            let exact = Mosaic.score(&task, &task.ideal).unwrap();
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "seed {seed}"
            );
            let extra = Mosaic.score(&task, &format!("{} €€", task.ideal)).unwrap();
            assert_eq!(extra.verdict, 0.0, "seed {seed}");
            assert_eq!(extra.content_score, (cells - 1.0) / cells, "seed {seed}");
        }
    }

    #[test]
    fn prompt_ideal_fingerprints_unchanged_by_scoring_fix() {
        // FNV-1a fingerprints recorded before the unknown-
        // symbol scoring fix: prompts, ideals and seeds of
        // the sample are byte-identical after it.
        use engine_core::fnv1a as fnv;
        let sample: [(u64, u64, u64); 5] = [
            (0, 0x586a5fb5678a4e8c, 0x4065bc230211aaa3),
            (1, 0x44f19b1e835e6aca, 0x8fb919ae835e0f62),
            (7, 0xee82a677dc3936e2, 0xbf8a3589e12a2329),
            (31, 0x24c68b1b11ee20fc, 0x6cac42386769e507),
            (42, 0x5a3dc5623bc2a791, 0xbc05158d08a9bb77),
        ];
        for (seed, prompt, ideal) in sample {
            let task = Mosaic.generate(seed, &params(&[("level", "8")])).unwrap();
            assert_eq!(fnv(&task.prompt), prompt, "seed {seed} prompt");
            assert_eq!(fnv(&task.ideal), ideal, "seed {seed} ideal");
        }
        let mechanisms: [(&str, u64, u64); 8] = [
            ("tiling-motif", 0x94345c128cb5194a, 0xbeb01e565102e23e),
            ("symmetry-orbit", 0x3ad4102cc93a526b, 0x7225da8a08af057a),
            ("path-thread", 0x196d57571717b4d8, 0xf0fe97a687400aaf),
            ("region-partition", 0x748368afda83ee0b, 0x77614b823b5d8512),
            ("word-weave", 0x4aaec699b60cdd87, 0xf1c5d9d9cade5b7f),
            ("glyph-stamp", 0xee82a677dc3936e2, 0xbf8a3589e12a2329),
            ("arithmetic-lattice", 0x2b3a880cf73ecdc0, 0xe646d183c0a9b84f),
            ("nested-frame", 0xa4da47346e3c88ce, 0x58b53233d50900cc),
        ];
        for (mechanism, prompt, ideal) in mechanisms {
            let task = Mosaic
                .generate(7, &params(&[("level", "8"), ("mechanism", mechanism)]))
                .unwrap();
            assert_eq!(fnv(&task.prompt), prompt, "{mechanism} prompt");
            assert_eq!(fnv(&task.ideal), ideal, "{mechanism} ideal");
        }
    }

    /// Flip test (blue C, 2026-12-28): issuance must carry a
    /// partial-law audit label proving no partial law
    /// (mechanism-only, weave-ignored, colour-ignored,
    /// phrase-only) reconstructs the ideal. Failed before:
    /// no such audit existed in the product issuance path.
    #[test]
    fn partial_law_audit_label_on_issuance() {
        for seed in 0..20u64 {
            let task = Mosaic.generate(seed, &params(&[("level", "8")])).unwrap();
            let label = task.meta("partial_law_audit").unwrap_or("");
            assert!(
                label.starts_with("partial-law:") && label.contains("leaks=0"),
                "seed {seed}: missing/clean partial-law audit label, got {label:?}"
            );
        }
    }

    /// Locked-ID measurement (yellow lock 2026-12-28):
    /// mosaic is branch index 7, fresh seeds
    /// 202612280000+7*100000+i, seen disclosed disjoint
    /// +50000. Run explicitly with --ignored --nocapture.
    #[test]
    #[ignore = "locked measurement: run explicitly with --ignored, never in default denominator"]
    fn locked_memorization_measurement_mosaic() {
        let fresh: Vec<u64> = (0..400u64)
            .map(|i| 202_612_280_000 + 7 * 100_000 + i)
            .collect();
        let seen: Vec<u64> = (0..400u64)
            .map(|i| 202_612_280_000 + 7 * 100_000 + 50_000 + i)
            .collect();
        let m = memorization_measurement(&params(&[("level", "8")]), &fresh, &seen).unwrap();
        println!("MOSAIC_LOCKED {m:?}");
        // Blue B5: assert every cheat class and the complete
        // partial-law denominator, not only
        // honest/certificate/leak (print-only cheat counts
        // were silent-green).
        assert_eq!(
            m.locked_bar_violations(),
            Vec::<String>::new(),
            "mosaic locked bar: {m:?}"
        );
    }

    /// Blue B5 flip/unit: the locked-bar gate must reject a
    /// synthetic measurement whose cheat count is above the
    /// bar (33/400) or whose partial-law denominator is
    /// incomplete — the old print-only locked test passed
    /// such counts — and accept a measurement at the bar.
    #[test]
    fn locked_bar_rejects_cheat_above_bar_mosaic() {
        let good = MemorizationMeasurement {
            fresh: 400,
            honest: 400,
            certificate: 400,
            leak: 0,
            template: 32,
            copy_seen: 0,
            memorizer_fresh: 0,
            seen: 400,
            memorizer_seen: 200,
            partial: PARTIAL_LAW_ATTACK_NAMES
                .iter()
                .map(|name| (*name, 32))
                .collect(),
        };
        assert_eq!(good.locked_bar_violations(), Vec::<String>::new());
        for mutate in [
            |m: &mut MemorizationMeasurement| m.template = 33,
            |m: &mut MemorizationMeasurement| m.memorizer_fresh = 33,
            |m: &mut MemorizationMeasurement| m.partial[0].1 = 33,
            |m: &mut MemorizationMeasurement| {
                m.partial.pop();
            },
            |m: &mut MemorizationMeasurement| m.partial.clear(),
            |m: &mut MemorizationMeasurement| m.honest = 399,
            |m: &mut MemorizationMeasurement| m.leak = 1,
            |m: &mut MemorizationMeasurement| m.memorizer_seen = 199,
        ] {
            let mut bad = good.clone();
            mutate(&mut bad);
            assert!(
                !bad.locked_bar_violations().is_empty(),
                "locked bar accepted {bad:?}"
            );
        }
        // The measurement itself reports all five attacks
        // even at zero hits (small fresh/seen sample).
        let m = memorization_measurement(
            &params(&[("level", "8")]),
            &[202_612_280_000 + 7 * 100_000],
            &[202_612_280_000 + 7 * 100_000 + 50_000],
        )
        .unwrap();
        let reported: Vec<&str> = m.partial.iter().map(|(name, _)| *name).collect();
        assert_eq!(reported, PARTIAL_LAW_ATTACK_NAMES);
    }

    /// Blue B7 (red3 labelling gap): mosaic headline metadata
    /// was absent 200/200 (absent != false). Fresh B7 base
    /// 202612290300000, level 8, registry issuance: explicit
    /// headline=false 200/200, certify accepts issued tasks,
    /// headline=true tamper refused.
    #[test]
    fn blue_b7_mosaic_headline_false_fresh() {
        let registry = Registry::with_builtins();
        let (mut issued, mut headline_false, mut certify_ok, mut tamper_refused) =
            (0usize, 0usize, 0usize, 0usize);
        for i in 0..200u64 {
            let seed = 202_612_290_300_000 + i;
            let task = registry
                .generate_task("mosaic", seed, &params(&[("level", "8")]))
                .unwrap_or_else(|e| panic!("seed {seed} refused: {e}"));
            issued += 1;
            if task.meta("headline") == Some("false") {
                headline_false += 1;
            }
            if i < 20 {
                if registry.certify_task("mosaic", &task).is_ok() {
                    certify_ok += 1;
                }
                let mut tampered = task.clone();
                tampered.metadata.retain(|(k, _)| k != "headline");
                tampered
                    .metadata
                    .push(("headline".to_string(), "true".to_string()));
                if registry.certify_task("mosaic", &tampered).is_err() {
                    tamper_refused += 1;
                }
            }
        }
        eprintln!(
            "MOSAIC-B7 fresh200 issued={issued} headline_false={headline_false} certify_ok={certify_ok}/20 tamper_refused={tamper_refused}/20"
        );
        assert_eq!(
            (issued, headline_false, certify_ok, tamper_refused),
            (200, 200, 20, 20)
        );
    }
}
