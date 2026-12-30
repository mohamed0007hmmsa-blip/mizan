//! AGI-necessity graded root (agi-graded-v1, 2026-12-28).
//!
//! Different root after two kills. The composite root was killed because
//! separation is GRADED by search width, not binary: a plain beam-4 solver
//! reached 17/100 and beam-8 49/100 at size L in greedy isolation (red
//! held-out), above the locked binary bar. This root therefore does not
//! claim binary separation. The score is a CURVE: success vs search
//! budget, and the capability estimate is the smallest budget reaching a
//! declared success threshold. Necessity is definition-relative with
//! graded thresholds; the posterior is conditional on declared prior /
//! sensitivity / false-pass-at-budget (see `rust/lean/AgiGraded.lean`,
//! where unconditional necessity, unconditional sufficiency, a single
//! unconditional posterior, and plain-beam monotonicity are refuted).
//!
//! Instrument: composite tasks from `agi_composite` (public API only).
//! The graded solver solves every stage exactly except Greedy, which it
//! solves by beam search over each board: partial paths are kept WITHOUT
//! node-state merging, scored by cumulative reward plus a lookahead
//! heuristic of depth `h` (max total reward of an `h`-step continuation).
//! Two modes:
//! - plain beam width `w`: one beam. NOT guaranteed monotone in `w`
//!   (wider beams can prune differently); measured, never assumed.
//! - cumulative budget `B`: per board, the best complete path found by
//!   any plain beam whose width is in [`WIDTHS`] and `<= B`. The
//!   candidate set is nested in `B`.
//!
//! Graded success is GREEDY-STAGE correctness (optimal path on every
//! board, stage value exact given the correct prefix): monotone in
//! cumulative budget by nestedness (proved abstractly in Lean).
//! Final-answer equality is NOT monotone even cumulatively -- a wrong
//! greedy value can collide downstream to the ideal final (~1/P luck)
//! and a wider budget can change the wrong value and lose the lucky
//! collision (observed on dev seeds: size L final w1:1/40, w2:0/40).
//! The observable final-answer curve is therefore measured and
//! reported separately ([`measure_final_curve`]), never conflated
//! with the graded stage curve. Exact DP with state merging
//! (`solve_plain`) is the ceiling a well-organised search reaches.
//!
//! Honest boundary: no real model is measured here, no theorem binds
//! this Rust module to capabilities (the soundness premise
//! `budget-needed -> capability` is an explicit open hypothesis in
//! Lean), and there is no CLI/leaderboard caller yet (module-in-crate,
//! wiring incomplete). Product headline stays refused: memorisation
//! ruler pass 0/11, fail 11/11, unknown 0/11. Locked denominator, bars
//! and key fingerprint: `root3/LOCK.md` in the round docs, hashed
//! before measurement.

use crate::agi_composite::{
    decode_stage, parse_prompt, solve_plain, solve_prompt, CompositeTask, StageData, Technique,
};
use std::collections::BTreeMap;

/// Locked cumulative-budget widths swept by the graded curve.
pub const WIDTHS: [usize; 10] = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32];

fn modu(x: i64, p: i64) -> i64 {
    x.rem_euclid(p)
}

/// Best complete path found on one board: (total reward, node path).
type BoardBest = (i64, Vec<usize>);

/// Edges of one board grouped by (step, src): list of (dst, reward).
type BoardMap = BTreeMap<(usize, usize), Vec<(usize, i64)>>;

fn board_edges(data: &StageData, board: usize) -> Option<BoardMap> {
    let StageData::Greedy { edges, .. } = data else {
        return None;
    };
    let mut map: BTreeMap<(usize, usize), Vec<(usize, i64)>> = BTreeMap::new();
    for &(b, s, u, v, reward) in edges {
        if b == board {
            map.entry((s, u)).or_default().push((v, reward));
        }
    }
    for outs in map.values_mut() {
        outs.sort();
    }
    Some(map)
}

/// Max total reward of a continuation of length `len` from `node` at
/// `step` (0 if `len == 0` or no continuation exists).
fn lookahead(
    map: &BoardMap,
    step: usize,
    node: usize,
    len: usize,
    memo: &mut BTreeMap<(usize, usize, usize), i64>,
) -> i64 {
    if len == 0 {
        return 0;
    }
    if let Some(&v) = memo.get(&(step, node, len)) {
        return v;
    }
    let v = match map.get(&(step, node)) {
        None => 0,
        Some(outs) => outs
            .iter()
            .map(|&(dst, r)| r + lookahead(map, step + 1, dst, len - 1, memo))
            .max()
            .unwrap_or(0),
    };
    memo.insert((step, node, len), v);
    v
}

/// Plain beam search on one board: keep the top-`width` partial paths
/// per layer by (cumulative + lookahead) score, deterministic
/// lexicographic tie-break, NO node-state merging. Paths are packed
/// 4 bits per node, first node most significant, so numeric order on
/// the packed word is lexicographic path order (node ids < 16 and
/// depth <= 15 in every generated tier; checked, not assumed).
fn beam_board(map: &BoardMap, start: usize, d: usize, width: usize, h: usize) -> Option<BoardBest> {
    if width == 0 || d > 15 || start >= 16 {
        return None;
    }
    // Partial path: (cumulative reward, current node, packed path).
    let mut beam: Vec<(i64, usize, u64)> = vec![(0, start, 0)];
    let mut memo = BTreeMap::new();
    for step in 0..d {
        let shift = 4 * (14 - step);
        let mut cand: Vec<(i64, i64, usize, u64)> = Vec::new();
        for &(cum, node, packed) in &beam {
            if let Some(outs) = map.get(&(step, node)) {
                for &(dst, reward) in outs {
                    if dst >= 16 {
                        return None;
                    }
                    let ncum = cum + reward;
                    let score =
                        ncum + lookahead(map, step + 1, dst, h.min(d - step - 1), &mut memo);
                    cand.push((score, ncum, dst, packed | ((dst as u64) << shift)));
                }
            }
        }
        if cand.is_empty() {
            return None;
        }
        // Highest score first; ties: higher cumulative, then
        // lexicographically smallest path (packed numeric order).
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.3.cmp(&b.3)));
        cand.truncate(width);
        beam = cand
            .into_iter()
            .map(|(_, cum, node, packed)| (cum, node, packed))
            .collect();
    }
    let (cum, _, packed) = beam
        .into_iter()
        .max_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)))?;
    let path = (0..d)
        .map(|step| ((packed >> (4 * (14 - step))) & 0xf) as usize)
        .collect();
    Some((cum, path))
}

/// Greedy stage value under a search budget. `cumulative = false`:
/// plain beam of exactly `budget` width. `cumulative = true`: per
/// board, best complete path over plain beams of width in [`WIDTHS`]
/// with width `<= budget` (nested candidate set, monotone success).
/// `h` is the lookahead depth of the beam heuristic.
pub fn graded_greedy_value(
    data: &StageData,
    p: i64,
    budget: usize,
    h: usize,
    cumulative: bool,
) -> Option<i64> {
    let StageData::Greedy {
        d, starts, weights, ..
    } = data
    else {
        return None;
    };
    if budget == 0 || weights.len() != starts.len() {
        return None;
    }
    let widths: Vec<usize> = if cumulative {
        let mut ws: Vec<usize> = WIDTHS.iter().copied().filter(|&w| w <= budget).collect();
        if ws.last() != Some(&budget) {
            ws.push(budget);
        }
        ws
    } else {
        vec![budget]
    };
    let mut total = 0i64;
    for (board, &start) in starts.iter().enumerate() {
        let map = board_edges(data, board)?;
        let mut best: Option<BoardBest> = None;
        for &w in &widths {
            let cand = beam_board(&map, start, *d, w, h)?;
            let better = match &best {
                None => true,
                Some(cur) => cand.0 > cur.0 || (cand.0 == cur.0 && cand.1 < cur.1),
            };
            if better {
                best = Some(cand);
            }
        }
        let (_, path) = best?;
        if path.len() != *d || weights[board].len() != *d {
            return None;
        }
        let check: i64 = (0..*d)
            .map(|step| weights[board][step] * (path[step] as i64 + 1))
            .sum();
        total = modu(total + modu(check, p), p);
    }
    Some(total)
}

/// Graded prompt solver: exact chain, Greedy stage under the declared
/// search budget. Returns the `FINAL=<v>` line it would answer.
pub fn graded_solve_prompt(
    prompt: &str,
    budget: usize,
    h: usize,
    cumulative: bool,
) -> Option<String> {
    let stages = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        vprev = if st.technique == Technique::Greedy {
            graded_greedy_value(&plain, st.p, budget, h, cumulative)?
        } else {
            solve_plain(&plain, st.p)?
        };
    }
    Some(format!("FINAL={vprev}"))
}

/// One point of a success-vs-budget curve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurvePoint {
    /// Search budget (beam width, or cumulative budget cap).
    pub width: usize,
    /// Tasks answered exactly at this budget.
    pub successes: usize,
    /// Tasks in the denominator.
    pub total: usize,
}

/// Decoded greedy stage of a prompt with its exact value, given the
/// correct honest prefix: (plain data, P, exact stage value).
fn greedy_stage(prompt: &str) -> Option<(StageData, i64, i64)> {
    let stages = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        let v = solve_plain(&plain, st.p)?;
        if st.technique == Technique::Greedy {
            return Some((plain, st.p, v));
        }
        vprev = v;
    }
    None
}

/// Optimal total reward on one board by exact DP (state merging).
fn optimal_board_total(map: &BoardMap, start: usize, d: usize) -> Option<i64> {
    let mut state: BTreeMap<usize, i64> = BTreeMap::from([(start, 0)]);
    for step in 0..d {
        let mut next: BTreeMap<usize, i64> = BTreeMap::new();
        for (&node, &cum) in &state {
            if let Some(outs) = map.get(&(step, node)) {
                for &(dst, reward) in outs {
                    let cand = cum + reward;
                    next.entry(dst)
                        .and_modify(|cur| *cur = (*cur).max(cand))
                        .or_insert(cand);
                }
            }
        }
        if next.is_empty() {
            return None;
        }
        state = next;
    }
    state.values().copied().max()
}

/// Per-task graded evaluation over [`WIDTHS`] (aligned by index).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GradedEval {
    /// Plain beam of exactly this width solves the greedy stage.
    pub plain_stage_correct: Vec<bool>,
    /// Cumulative budget up to this width solves the greedy stage.
    /// Monotone non-decreasing by nestedness.
    pub cumulative_stage_correct: Vec<bool>,
    /// Cumulative budget answer equals the exact final line.
    /// NOT guaranteed monotone (downstream collision luck).
    pub cumulative_final_correct: Vec<bool>,
    /// Smallest cumulative width solving the greedy stage, if any.
    pub minimal_width: Option<usize>,
}

/// Evaluate one prompt over all swept widths in one pass.
pub fn evaluate_task(prompt: &str, h: usize) -> Option<GradedEval> {
    let stages = parse_prompt(prompt)?;
    let exact_final = solve_prompt(prompt)?;
    // Honest walk to the greedy stage.
    let mut vprev = 0i64;
    let mut greedy_idx = None;
    let mut greedy_plain = None;
    for (idx, st) in stages.iter().enumerate() {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        if st.technique == Technique::Greedy {
            greedy_idx = Some(idx);
            greedy_plain = Some((plain, st.p));
            break;
        }
        vprev = solve_plain(&plain, st.p)?;
    }
    let (data, p) = greedy_plain?;
    let gidx = greedy_idx?;
    let StageData::Greedy {
        d, starts, weights, ..
    } = &data
    else {
        return None;
    };
    let maps: Vec<_> = (0..starts.len())
        .map(|b| board_edges(&data, b))
        .collect::<Option<Vec<_>>>()?;
    let optimal: Vec<i64> = maps
        .iter()
        .zip(starts.iter())
        .map(|(map, &start)| optimal_board_total(map, start, *d))
        .collect::<Option<Vec<_>>>()?;
    // Plain beam best per width per board.
    let mut plain_stage_correct = Vec::with_capacity(WIDTHS.len());
    let mut cumulative_stage_correct = Vec::with_capacity(WIDTHS.len());
    let mut cumulative_final_correct = Vec::with_capacity(WIDTHS.len());
    let mut cum_best: Vec<Option<BoardBest>> = vec![None; starts.len()];
    for &w in &WIDTHS {
        let mut plain_ok = true;
        for (board, map) in maps.iter().enumerate() {
            let cand = beam_board(map, starts[board], *d, w, h)?;
            if cand.0 != optimal[board] {
                plain_ok = false;
            }
            let better = match &cum_best[board] {
                None => true,
                Some(cur) => cand.0 > cur.0 || (cand.0 == cur.0 && cand.1 < cur.1),
            };
            if better {
                cum_best[board] = Some(cand);
            }
        }
        plain_stage_correct.push(plain_ok);
        let cum_ok = cum_best
            .iter()
            .zip(optimal.iter())
            .all(|(best, &opt)| best.as_ref().map(|b| b.0) == Some(opt));
        cumulative_stage_correct.push(cum_ok);
        // Cumulative greedy value, then exact chain to the final.
        let mut gvalue = 0i64;
        for (board, best) in cum_best.iter().enumerate() {
            let (_, path) = best.as_ref()?;
            let check: i64 = (0..*d)
                .map(|step| weights[board][step] * (path[step] as i64 + 1))
                .sum();
            gvalue = modu(gvalue + modu(check, p), p);
        }
        let mut v = gvalue;
        let mut ok = true;
        for st in &stages[gidx + 1..] {
            let k = modu(st.a * v + st.b, st.p);
            let plain = decode_stage(&st.data, st.p, k);
            match solve_plain(&plain, st.p) {
                Some(nv) => v = nv,
                None => {
                    ok = false;
                    break;
                }
            }
        }
        cumulative_final_correct.push(ok && format!("FINAL={v}") == exact_final);
    }
    let minimal_width = WIDTHS
        .iter()
        .zip(cumulative_stage_correct.iter())
        .find(|(_, &ok)| ok)
        .map(|(&w, _)| w);
    Some(GradedEval {
        plain_stage_correct,
        cumulative_stage_correct,
        cumulative_final_correct,
        minimal_width,
    })
}

/// Measure the graded stage-correct success curve over a denominator.
/// Widths outside [`WIDTHS`] are computed directly per task.
pub fn measure_curve(
    tasks: &[CompositeTask],
    widths: &[usize],
    h: usize,
    cumulative: bool,
) -> Vec<CurvePoint> {
    let evals: Vec<Option<GradedEval>> =
        tasks.iter().map(|t| evaluate_task(&t.prompt, h)).collect();
    widths
        .iter()
        .map(|&width| {
            let successes = match WIDTHS.iter().position(|&w| w == width) {
                Some(i) => evals
                    .iter()
                    .filter(|e| {
                        e.as_ref().is_some_and(|e| {
                            if cumulative {
                                e.cumulative_stage_correct[i]
                            } else {
                                e.plain_stage_correct[i]
                            }
                        })
                    })
                    .count(),
                None => tasks
                    .iter()
                    .filter(|t| match greedy_stage(&t.prompt) {
                        Some((data, p, exact)) => {
                            graded_greedy_value(&data, p, width, h, cumulative) == Some(exact)
                        }
                        None => false,
                    })
                    .count(),
            };
            CurvePoint {
                width,
                successes,
                total: tasks.len(),
            }
        })
        .collect()
}

/// Observable final-answer curve (cumulative budgets in [`WIDTHS`]).
/// Reported beside the graded stage curve; non-monotonicity here is
/// downstream collision luck, declared, not hidden.
pub fn measure_final_curve(tasks: &[CompositeTask], h: usize) -> Vec<CurvePoint> {
    let evals: Vec<Option<GradedEval>> =
        tasks.iter().map(|t| evaluate_task(&t.prompt, h)).collect();
    WIDTHS
        .iter()
        .enumerate()
        .map(|(i, &width)| CurvePoint {
            width,
            successes: evals
                .iter()
                .filter(|e| e.as_ref().is_some_and(|e| e.cumulative_final_correct[i]))
                .count(),
            total: tasks.len(),
        })
        .collect()
}

/// Capability estimate: smallest width on the curve whose success
/// fraction reaches `num/den` (exact integer comparison), or `None`
/// if no swept width reaches it (estimate is then `> max width`,
/// never silently the max width).
pub fn budget_for_threshold(curve: &[CurvePoint], num: usize, den: usize) -> Option<usize> {
    curve
        .iter()
        .find(|pt| pt.total > 0 && pt.successes * den >= num * pt.total)
        .map(|pt| pt.width)
}

/// Per-task capability estimate: smallest cumulative width in
/// [`WIDTHS`] solving the greedy stage, or `None` if even the widest
/// swept budget fails (exact DP may still succeed; that gap is the
/// measured organisation advantage).
pub fn minimal_width(prompt: &str, h: usize) -> Option<usize> {
    evaluate_task(prompt, h)?.minimal_width
}

/// True iff the curve is non-decreasing in successes as width grows.
/// Expected for cumulative curves by construction; plain-beam curves
/// are checked, never assumed.
pub fn curve_is_monotone(curve: &[CurvePoint]) -> bool {
    curve.windows(2).all(|w| w[0].successes <= w[1].successes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agi_composite::{
        issue_task, key_fingerprint, prompt_leaks, task_id, verify_certificate, verify_with_seed,
    };

    // Declared public fixture key (dev only, proves nothing secret).
    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Measurement key, revealed after the yellow lock (fingerprint in
    // root3/LOCK.md) so the parent can rerun the locked measurement.
    const MEASURE_KEY: u128 = 0x9f3a_71c4_55d2_08be_1a6f_93d7_c802_4b5e;

    fn batch(key: u128, sizes: &[usize], seeds: std::ops::Range<usize>) -> Vec<CompositeTask> {
        let mut out = Vec::new();
        for &size in sizes {
            for seed in seeds.clone() {
                out.push(issue_task(key, size, seed).expect("valid size"));
            }
        }
        out
    }

    fn show(label: &str, curve: &[CurvePoint]) {
        let pts: Vec<String> = curve
            .iter()
            .map(|p| format!("w{}:{}/{}", p.width, p.successes, p.total))
            .collect();
        println!("{label} {}", pts.join(" "));
    }

    #[test]
    fn dev_cumulative_monotone_and_exact_ceiling() {
        // Dev seeds only (composite locked batch), fixture key.
        let tasks = batch(FIXTURE_KEY, &[0, 1, 2], 7000..7040);
        assert_eq!(tasks.len(), 120);
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let curve = measure_curve(&sub, &WIDTHS, 1, true);
            show(&format!("dev cumulative stage size{size}"), &curve);
            show(
                &format!("dev cumulative final size{size}"),
                &measure_final_curve(&sub, 1),
            );
            assert!(curve_is_monotone(&curve), "size {size}");
            // Exact DP ceiling: honest solver solves all.
            let exact = sub
                .iter()
                .filter(|t| solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()))
                .count();
            assert_eq!(exact, 40, "size {size}");
        }
        // Per-task minimal width: stage-correct at that width and at
        // no smaller swept width; cumulative stage curve per task is
        // monotone (nestedness), final curve need not be.
        for t in &tasks {
            let e = evaluate_task(&t.prompt, 1).expect("eval");
            assert!(e.cumulative_stage_correct.windows(2).all(|w| !w[0] || w[1]));
            match e.minimal_width {
                Some(w) => {
                    let i = WIDTHS.iter().position(|&x| x == w).unwrap();
                    assert!(e.cumulative_stage_correct[i]);
                    assert!(e.cumulative_stage_correct[..i].iter().all(|&ok| !ok));
                }
                None => assert!(e.cumulative_stage_correct.iter().all(|&ok| !ok)),
            }
        }
        // budget_for_threshold: exact integer semantics.
        let curve = vec![
            CurvePoint {
                width: 1,
                successes: 3,
                total: 40,
            },
            CurvePoint {
                width: 8,
                successes: 36,
                total: 40,
            },
        ];
        assert_eq!(budget_for_threshold(&curve, 9, 10), Some(8));
        assert_eq!(budget_for_threshold(&curve, 1, 1), None);
        assert_eq!(budget_for_threshold(&[], 9, 10), None);
        // Invalid inputs rejected.
        assert!(graded_solve_prompt("nonsense", 4, 1, true).is_none());
        assert!(graded_solve_prompt(&tasks[0].prompt, 0, 1, true).is_none());
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_graded_measurement() {
        // Yellow lock root3/LOCK.md: sizes {0,1,2} x seeds 7300..7339.
        assert_eq!(
            key_fingerprint(MEASURE_KEY),
            "bb28ef3ddd16d3e730f2a778efc9c9c9c6d526e1e12fd0e7473f83d228c8b273"
        );
        let tasks = batch(MEASURE_KEY, &[0, 1, 2], 7300..7340);
        assert_eq!(tasks.len(), 120);
        // G1 honest/cert/unique, leak, forgery.
        let mut honest = 0;
        let mut cert = 0;
        let mut leaks = 0;
        let mut forgery_accepted = 0;
        for t in &tasks {
            if solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()) {
                honest += 1;
            }
            if verify_certificate(MEASURE_KEY, t) {
                cert += 1;
            }
            if prompt_leaks(MEASURE_KEY, t) {
                leaks += 1;
            }
            // 7 mutations.
            if verify_with_seed(MEASURE_KEY, t, t.seed + 1) {
                forgery_accepted += 1;
            }
            let mut m = t.clone();
            m.task_id = task_id(t.size, t.seed + 1);
            if verify_certificate(MEASURE_KEY, &m) {
                forgery_accepted += 1;
            }
            let mut m = t.clone();
            m.ideal = if t.ideal == "FINAL=0" {
                "FINAL=1"
            } else {
                "FINAL=0"
            }
            .into();
            if verify_certificate(MEASURE_KEY, &m) {
                forgery_accepted += 1;
            }
            let mut m = t.clone();
            m.prompt.push('\n');
            if verify_certificate(MEASURE_KEY, &m) {
                forgery_accepted += 1;
            }
            let mut m = t.clone();
            m.certificate = m.certificate.replace("MAC=", "MAC=0");
            if verify_certificate(MEASURE_KEY, &m) {
                forgery_accepted += 1;
            }
            if verify_certificate(MEASURE_KEY ^ 1, t) {
                forgery_accepted += 1;
            }
            if verify_certificate(0, t) {
                forgery_accepted += 1;
            }
        }
        println!(
            "G1 honest {honest}/120 cert {cert}/120 leak {leaks}/120 forgery_accepted {forgery_accepted}/840"
        );
        assert_eq!((honest, cert, leaks, forgery_accepted), (120, 120, 0, 0));

        // G2/G3/G4 curves per size.
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let curve = measure_curve(&sub, &WIDTHS, 1, true);
            show(&format!("locked cumulative stage size{size}"), &curve);
            show(
                &format!("locked cumulative final size{size}"),
                &measure_final_curve(&sub, 1),
            );
            assert!(curve_is_monotone(&curve), "G2 size {size}");
            let exact = sub
                .iter()
                .filter(|t| solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()))
                .count();
            assert_eq!(exact, 40, "G2 exact size {size}");
            let est = budget_for_threshold(&curve, 9, 10);
            println!("size{size} budget_for_90pct {est:?}");
            if size == 2 {
                let at = |w: usize| curve.iter().find(|p| p.width == w).unwrap().successes;
                println!("G3 L w1 {}/40 w4 {}/40 w8 {}/40", at(1), at(4), at(8));
                assert!(at(1) <= 8, "G3 w1 {}", at(1));
                assert!(at(4) <= 24, "G3 w4 {}", at(4));
                assert!(at(8) <= 32, "G3 w8 {}", at(8));
                // G4: 90% needs budget >= 8, or beyond swept widths.
                assert!(est.is_none_or(|w| w >= 8), "G4 est {est:?}");
                // Per-task minimal-width distribution at L.
                let mut dist = [0usize; 11];
                for t in &sub {
                    match minimal_width(&t.prompt, 1) {
                        Some(w) => dist[WIDTHS.iter().position(|&x| x == w).unwrap()] += 1,
                        None => dist[10] += 1,
                    }
                }
                println!("L minimal-width dist {dist:?} (last = >32/none)");
                assert_eq!(dist.iter().sum::<usize>(), 40);
            }
        }

        // G5 schema attacks.
        let constant = tasks.iter().filter(|t| t.ideal == "FINAL=0").count();
        println!("G5 constant FINAL=0 {constant}/120");
        assert!(constant <= 2, "G5 constant {constant}");
        let large: Vec<CompositeTask> = tasks.iter().filter(|t| t.size == 2).cloned().collect();
        for h in [0usize, 1, 2] {
            let c = measure_curve(&large, &[1], h, false);
            println!("G5 plain w1 h{h} {}/40", c[0].successes);
            assert!(c[0].successes <= 8, "G5 w1 h{h} {}", c[0].successes);
        }
        let c = measure_curve(&large, &[2], 1, false);
        println!("G5 plain w2 h1 {}/40", c[0].successes);
        assert!(c[0].successes <= 12, "G5 w2 {}", c[0].successes);
    }

    #[test]
    fn red_held_out_fresh() {
        // Fresh seeds 7400..7499, size L, attack variants locked in LOCK.md.
        let tasks = batch(MEASURE_KEY, &[2], 7400..7500);
        assert_eq!(tasks.len(), 100);
        let leaks = tasks
            .iter()
            .filter(|t| prompt_leaks(MEASURE_KEY, t))
            .count();
        let exact = tasks
            .iter()
            .filter(|t| solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()))
            .count();
        println!("red leak {leaks}/100 exact {exact}/100");
        assert_eq!((leaks, exact), (0, 100));
        for h in [0usize, 1, 2] {
            let c = measure_curve(&tasks, &[1, 2], h, false);
            show(&format!("red plain h{h}"), &c);
            for p in &c {
                assert!(p.successes <= 25, "RED w{} h{h} {}", p.width, p.successes);
            }
        }
        let c = measure_curve(&tasks, &[4], 1, false);
        println!("red plain w4 h1 {}/100", c[0].successes);
        assert!(c[0].successes <= 40, "RED w4 {}", c[0].successes);
        let curve = measure_curve(&tasks, &WIDTHS, 1, true);
        show("red cumulative stage", &curve);
        show("red cumulative final", &measure_final_curve(&tasks, 1));
        assert!(curve_is_monotone(&curve), "RED cumulative monotone");
        // Plain-beam non-monotonicity is measured, not assumed away.
        let plain = measure_curve(&tasks, &WIDTHS, 1, false);
        show("red plain curve", &plain);
        println!("red plain monotone {}", curve_is_monotone(&plain));
    }

    #[test]
    fn blind_fresh_check() {
        // Fresh seeds 7500..7539, all sizes, bars G2 + width-1 L.
        let tasks = batch(MEASURE_KEY, &[0, 1, 2], 7500..7540);
        assert_eq!(tasks.len(), 120);
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let curve = measure_curve(&sub, &WIDTHS, 1, true);
            show(&format!("blind cumulative stage size{size}"), &curve);
            show(
                &format!("blind cumulative final size{size}"),
                &measure_final_curve(&sub, 1),
            );
            assert!(curve_is_monotone(&curve), "blind monotone size {size}");
            let exact = sub
                .iter()
                .filter(|t| solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()))
                .count();
            assert_eq!(exact, 40, "blind exact size {size}");
            if size == 2 {
                assert!(curve[0].successes <= 8, "blind w1 L {}", curve[0].successes);
            }
        }
    }
}
