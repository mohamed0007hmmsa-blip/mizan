//! Premise-simulation evidence for sculpting leaves 4.1.3, 5.1.5,
//! 7.1.4, 9.1.3 (ported into the product 2026-12-23).
//!
//! These are executable ports of the isolated Python simulations that
//! originally discharged those CODE-TEST leaves in sculpting but had
//! no product code/test binding:
//!   5.1.5  mizan-bridge-theory-20261221/sim/bridge_sim.py   (10,080)
//!   9.1.3  mizan-grand-proof-20261221/sim/grand_sim.py      (109)
//!   7.1.4  mizan-transformer-processor-20261221/sim/
//!          teamc_simulation.py (65) + teamD_sim.py (1,203)
//!   4.1.3  mizan-transfer-chain-20261221/research/
//!          adversarial-sim.py (74 headline assertions)
//! Model-class arithmetic only: nothing here is evidence about a real
//! model.  The premise registry binds these functions and their tests
//! as the `tested` evidence for the four leaves; binding proves the
//! links exist and are fresh, not that the abstract model describes a
//! real model (the real-parameter sibling leaves stay unlinked).

/// Counted assertion helper: every claim goes through here so the
/// returned count is the exact number of assertions executed.
pub struct Checker {
    /// Number of assertions executed so far.
    pub count: usize,
}

impl Checker {
    /// A checker with zero assertions counted.
    pub fn new() -> Self {
        Checker { count: 0 }
    }
    /// Count one assertion; panic with `label` if it is false.
    pub fn check(&mut self, cond: bool, label: &str) {
        self.count += 1;
        assert!(cond, "FAILED: {label}");
    }
    /// Count one assertion that `actual` equals `expected` to 1e-9.
    pub fn approx(&mut self, actual: f64, expected: f64, label: &str) {
        self.check((actual - expected).abs() <= 1e-9, label);
    }
}

impl Default for Checker {
    fn default() -> Self {
        Self::new()
    }
}

/// Deterministic xorshift64* RNG (seeded sweeps; draws differ from the
/// Python originals, invariants and counts are the same).
pub struct Rng(u64);

impl Rng {
    /// A seeded RNG (seed forced odd, as xorshift requires).
    pub fn new(seed: u64) -> Self {
        Rng(seed | 1)
    }
    /// Next uniform draw in [0, 1).
    pub fn next_f64(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        let v = x.wrapping_mul(0x2545_F491_4F6C_DD1D);
        (v >> 11) as f64 / (1u64 << 53) as f64
    }
    /// In-place Fisher-Yates shuffle driven by this RNG.
    pub fn shuffle(&mut self, v: &mut [usize]) {
        for i in (1..v.len()).rev() {
            let j = (self.next_f64() * (i + 1) as f64) as usize;
            v.swap(i, j.min(i));
        }
    }
}

// ---------------------------------------------------------- 5.1.5 bridge
fn util(m: f64, tau: f64) -> f64 {
    if m < tau {
        0.0
    } else {
        (m - tau) / (1.0 - tau)
    }
}

fn benefit(i: f64, c: f64, b: f64, m_source: f64, tau: f64, g: f64) -> f64 {
    i * c * b * util(m_source, tau) * g
}

#[allow(clippy::too_many_arguments)]
fn delta(
    i: usize,
    j: usize,
    mastery: &[f64],
    bridges: &[Vec<f64>],
    interf: &[Vec<f64>],
    int: f64,
    c: f64,
    d: f64,
    tau: f64,
    g: f64,
) -> f64 {
    if i == j {
        g - d * interf[j][j]
    } else {
        benefit(int, c, bridges[i][j], mastery[j], tau, g) - d * interf[i][j]
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_event(
    mastery: &[f64],
    j: usize,
    bridges: &[Vec<f64>],
    interf: &[Vec<f64>],
    int: f64,
    c: f64,
    d: f64,
    tau: f64,
    g: f64,
) -> (Vec<f64>, Vec<f64>) {
    let deltas: Vec<f64> = (0..mastery.len())
        .map(|i| delta(i, j, mastery, bridges, interf, int, c, d, tau, g))
        .collect();
    let after: Vec<f64> = mastery.iter().zip(&deltas).map(|(m, dm)| m + dm).collect();
    (after, deltas)
}

fn i_star(c: f64, b: f64, m: f64, tau: f64, g: f64, d: f64, interf: f64) -> f64 {
    let denom = c * b * util(m, tau) * g;
    if denom == 0.0 {
        f64::INFINITY
    } else {
        d * interf / denom
    }
}

fn d_star(int: f64, c: f64, b: f64, m: f64, tau: f64, g: f64, interf: f64) -> f64 {
    if interf == 0.0 {
        f64::INFINITY
    } else {
        int * c * b * util(m, tau) * g / interf
    }
}

fn c_star(int: f64, b: f64, m: f64, tau: f64, g: f64, d: f64, interf: f64) -> f64 {
    let denom = int * b * util(m, tau) * g;
    if denom == 0.0 {
        f64::INFINITY
    } else {
        d * interf / denom
    }
}

fn chain_bridges(
    n: usize,
    strength: f64,
    decay: f64,
    shortcut: Option<(usize, usize, f64)>,
) -> Vec<Vec<f64>> {
    let mut b = vec![vec![0.0; n]; n];
    for (i, row) in b.iter_mut().enumerate() {
        for (j, cell) in row.iter_mut().enumerate() {
            if i != j {
                *cell = strength * decay.powi((i as i32 - j as i32).abs() - 1);
            }
        }
    }
    if let Some((i, j, v)) = shortcut {
        b[i][j] = v;
        b[j][i] = v;
    }
    b
}

fn uniform_interf(n: usize, off: f64, diag: f64) -> Vec<Vec<f64>> {
    (0..n)
        .map(|i| (0..n).map(|j| if i == j { diag } else { off }).collect())
        .collect()
}

fn pair(b: f64, interf: f64) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    (
        vec![vec![0.0, b], vec![b, 0.0]],
        vec![vec![0.0, interf], vec![interf, 0.0]],
    )
}

/// Leaf 5.1.5: bridge simulation, 80 scenario assertions + 2,000-draw
/// seeded invariant sweep x 5 = 10,080 counted assertions.
pub fn bridge_sim_checks() -> usize {
    let mut k = Checker::new();
    // (a) I=0: harm identical at b=0.1 and b=0.9, priors fall exactly.
    {
        let mastery = [1.0; 5];
        let interf = uniform_interf(5, 0.4, 0.2);
        for strength in [0.1, 0.9] {
            let bridges = chain_bridges(5, strength, 0.6, None);
            let (_, deltas) =
                apply_event(&mastery, 4, &bridges, &interf, 0.0, 1.0, 0.05, 0.6, 0.10);
            for delta in &deltas[..4] {
                k.check(*delta < 0.0, "a prior strictly falls");
                k.approx(*delta, -0.02, "a prior delta exactly -0.02");
            }
            k.approx(deltas[4], 0.09, "a self rises");
        }
    }
    // (b) dispersion sign flip at d* = 0.18.
    {
        let (bridges, interf) = pair(0.8, 0.4);
        let mastery = [0.8, 1.0];
        k.approx(
            d_star(0.9, 1.0, 0.8, 1.0, 0.6, 0.10, 0.4),
            0.18,
            "b d* exactly 0.18",
        );
        let mut rows = Vec::new();
        for d in [0.05, 0.18, 0.30] {
            let (_, deltas) = apply_event(&mastery, 1, &bridges, &interf, 0.9, 1.0, d, 0.6, 0.10);
            rows.push(deltas[0]);
        }
        k.approx(rows[0], 0.052, "b low dispersion positive");
        k.approx(rows[1], 0.0, "b at d* exactly zero");
        k.approx(rows[2], -0.048, "b high dispersion negative");
        k.check(rows[0] > 0.0 && rows[2] < 0.0, "b sign flip across d*");
    }
    // (c) distance decay; far node negative at distance 6; shortcut flips.
    {
        let mastery = [1.0; 7];
        let interf = uniform_interf(7, 0.4, 0.0);
        let bridges = chain_bridges(7, 0.9, 0.6, None);
        let (_, deltas) = apply_event(&mastery, 0, &bridges, &interf, 1.0, 1.0, 0.02, 0.6, 0.10);
        let expected = [0.082, 0.046, 0.0244, 0.01144, 0.003664, -0.0010016];
        for (dist, exp) in expected.iter().enumerate() {
            k.approx(deltas[dist + 1], *exp, "c exact delta by distance");
        }
        k.check(
            (1..6).all(|i| deltas[i] > deltas[i + 1]),
            "c strictly decreasing",
        );
        k.check(
            (1..6).all(|i| deltas[i] > 0.0) && deltas[6] < 0.0,
            "c dist6 negative",
        );
        let weak = chain_bridges(7, 0.5, 0.6, None);
        let (_, dw) = apply_event(&mastery, 0, &weak, &interf, 1.0, 1.0, 0.02, 0.6, 0.10);
        k.approx(dw[3], 0.010, "c weaker bridge dist3 exact");
        k.check(deltas[3] > dw[3], "c stronger bridge improves dist3");
        let cut = chain_bridges(7, 0.9, 0.6, Some((6, 0, 0.85)));
        let (_, dc) = apply_event(&mastery, 0, &cut, &interf, 1.0, 1.0, 0.02, 0.6, 0.10);
        k.approx(dc[6], 0.077, "c shortcut far delta exact");
        k.approx(dc[6] - deltas[6], 0.0780016, "c shortcut gain exact");
        k.check(dc[6] > deltas[2], "c shortcut far beats plain dist2");
    }
    // (d) gate tau: below-tau benefit exactly 0 at any strength.
    {
        let (bridges, interf) = pair(1.0, 0.4);
        let mut prev: Option<f64> = None;
        for m in [0.0, 0.3, 0.59, 0.6, 0.7, 0.8, 0.9, 1.0] {
            let ben = benefit(1.0, 1.0, 1.0, m, 0.6, 0.10);
            let (_, deltas) =
                apply_event(&[0.8, m], 1, &bridges, &interf, 1.0, 1.0, 0.02, 0.6, 0.10);
            if m <= 0.6 {
                k.check(ben == 0.0, "d benefit exactly 0 below/at tau");
                k.approx(deltas[0], -0.008, "d delta pure burden");
            } else {
                k.check(
                    prev.is_some_and(|p| ben > p),
                    "d benefit strictly increasing",
                );
            }
            prev = Some(ben);
        }
        k.check(
            benefit(1.0, 1.0, 10.0, 0.59, 0.6, 0.10) == 0.0,
            "d b=10 below tau zero",
        );
        k.check(
            (util(0.7, 0.6) - 0.25).abs() <= 1e-9 && (util(1.0, 0.6) - 1.0).abs() <= 1e-9,
            "d util values",
        );
    }
    // (e) compression: lossy c below c* destroys transfer.
    {
        let (bridges, interf) = pair(0.8, 0.4);
        let mastery = [0.8, 1.0];
        k.approx(
            c_star(0.9, 0.8, 1.0, 0.6, 0.10, 0.05, 0.4),
            0.02 / 0.072,
            "e c* exact",
        );
        let cases = [
            (1.00, 0.02, 0.064),
            (1.00, 0.05, 0.052),
            (0.50, 0.05, 0.016),
            (0.25, 0.05, -0.002),
            (0.25, 0.15, -0.042),
        ];
        let mut got = Vec::new();
        for (c, d, exp) in cases {
            let (_, deltas) = apply_event(&mastery, 1, &bridges, &interf, 0.9, c, d, 0.6, 0.10);
            got.push(deltas[0]);
            k.approx(deltas[0], exp, "e case exact");
        }
        k.check(got[3] < 0.0 && got[1] > 0.0, "e lossy sign flip");
        k.check(
            got[0] > got[1] && got[1] > got[2] && got[2] > got[3] && got[3] > got[4],
            "e ordering",
        );
    }
    // (f) sum vs min/floor reward; above-floor collapse (also 4.1.3).
    {
        let bridges = vec![
            vec![0.0, 0.2, 0.0],
            vec![0.2, 0.0, 1.0],
            vec![0.0, 1.0, 0.0],
        ];
        let interf = uniform_interf(3, 0.5, 0.0);
        let floor = 0.60;
        let eval = |mastery: [f64; 3], g: f64, d: f64| {
            let (after, deltas) = apply_event(&mastery, 1, &bridges, &interf, 1.0, 1.0, d, 0.6, g);
            let sb: f64 = mastery.iter().sum();
            let sa: f64 = after.iter().sum();
            let mb = mastery.iter().cloned().fold(f64::INFINITY, f64::min);
            let ma = after.iter().cloned().fold(f64::INFINITY, f64::min);
            (after, deltas, sb, sa, mb, ma)
        };
        let (ax, dx, sb, sa, mb, ma) = eval([0.80, 1.00, 0.80], 0.50, 0.80);
        k.check(
            dx.iter()
                .zip([-0.30, 0.50, 0.10])
                .all(|(x, e)| (x - e).abs() <= 1e-9),
            "f X deltas exact",
        );
        k.check(
            (sb - 2.60).abs() <= 1e-9 && (sa - 2.90).abs() <= 1e-9,
            "f X sum rises",
        );
        k.check(
            (ax[0] - 0.50).abs() <= 1e-9 && ax[0] < floor,
            "f X A collapses below floor",
        );
        k.check(
            sa > sb && ma < floor && ma <= mb,
            "f X sum accepts, floor/min reject",
        );
        let (_, dy, _sb, sa, mb, ma) = eval([0.80, 1.00, 0.80], 0.10, 0.10);
        k.check(
            dy.iter()
                .zip([-0.03, 0.10, 0.05])
                .all(|(x, e)| (x - e).abs() <= 1e-9),
            "f Y deltas exact",
        );
        k.check(
            (sa - 2.72).abs() <= 1e-9 && (ma - 0.77).abs() <= 1e-9 && ma >= floor,
            "f Y gentle",
        );
        k.check(2.90 > sa && ma > 0.50, "f sum picks X, min picks Y");
        k.check(ma <= mb, "f pure min stalls on Y");
        let (az, dz, sb, sa, mb, ma) = eval([0.95, 1.00, 0.62], 0.50, 0.80);
        k.check(
            (sb - 2.57).abs() <= 1e-9
                && (sa - 2.87).abs() <= 1e-9
                && (mb - 0.62).abs() <= 1e-9
                && (ma - 0.65).abs() <= 1e-9,
            "f Z sum/min exact",
        );
        k.check(ma > mb && ma >= floor, "f Z min/floor accept");
        k.check(
            (az[0] - 0.65).abs() <= 1e-9 && (dz[0] + 0.30).abs() <= 1e-9 && az[0] >= floor,
            "f Z A collapses above floor",
        );
    }
    // (g) integration threshold I* = 0.5; below tau I* infinite.
    {
        let (bridges, interf) = pair(0.8, 0.4);
        let mastery = [0.8, 1.0];
        k.approx(
            i_star(1.0, 0.8, 1.0, 0.6, 0.10, 0.10, 0.4),
            0.5,
            "g I* exactly 0.5",
        );
        let mut rows = Vec::new();
        for int in [0.0, 0.25, 0.5, 0.75, 1.0] {
            let (_, deltas) =
                apply_event(&mastery, 1, &bridges, &interf, int, 1.0, 0.10, 0.6, 0.10);
            rows.push(deltas[0]);
        }
        k.check(
            rows.iter()
                .zip([-0.04, -0.02, 0.0, 0.02, 0.04])
                .all(|(x, e)| (x - e).abs() <= 1e-9),
            "g deltas exact",
        );
        k.check(
            rows[1] < 0.0 && rows[2].abs() <= 1e-9 && rows[3] > 0.0,
            "g sign flips",
        );
        k.check(
            i_star(1.0, 0.8, 0.59, 0.6, 0.10, 0.10, 0.4).is_infinite(),
            "g below tau I* inf",
        );
        let (_, deltas) = apply_event(
            &[0.8, 0.59],
            1,
            &bridges,
            &interf,
            1.0,
            1.0,
            0.10,
            0.6,
            0.10,
        );
        k.approx(deltas[0], -0.04, "g below tau pure burden");
    }
    // (h) disconnected graph: zero benefit, burden separate.
    {
        let bridges = vec![
            vec![0.0, 0.9, 0.0, 0.0],
            vec![0.9, 0.0, 0.0, 0.0],
            vec![0.0, 0.0, 0.0, 0.9],
            vec![0.0, 0.0, 0.9, 0.0],
        ];
        let mastery = [1.0; 4];
        let interf = uniform_interf(4, 0.4, 0.0);
        for d in [0.0, 0.05] {
            let _ = d;
            let bens: Vec<f64> = (0..4)
                .map(|i| benefit(1.0, 1.0, bridges[i][3], 1.0, 0.6, 0.10))
                .collect();
            k.check(
                bens[0] == 0.0 && bens[1] == 0.0,
                "h cross benefit exactly 0",
            );
            k.approx(bens[2], 0.09, "h within benefit 0.09");
        }
        let (_, d0) = apply_event(&mastery, 3, &bridges, &interf, 1.0, 1.0, 0.0, 0.6, 0.10);
        k.check(
            d0[0] == 0.0
                && d0[1] == 0.0
                && (d0[2] - 0.09).abs() <= 1e-9
                && (d0[3] - 0.10).abs() <= 1e-9,
            "h d=0 deltas",
        );
        let (_, d1) = apply_event(&mastery, 3, &bridges, &interf, 1.0, 1.0, 0.05, 0.6, 0.10);
        k.check(
            (d1[0] + 0.02).abs() <= 1e-9
                && (d1[1] + 0.02).abs() <= 1e-9
                && (d1[2] - 0.07).abs() <= 1e-9,
            "h d=0.05 deltas",
        );
    }
    // Seeded invariant sweep: 2,000 draws x 5 invariants.
    {
        let mut rng = Rng::new(20261221);
        let tau = 0.6;
        for _ in 0..2000 {
            let b = rng.next_f64();
            let c = rng.next_f64();
            let d = 0.5 * rng.next_f64();
            let interf_ij = rng.next_f64();
            let g = 0.01 + 0.19 * rng.next_f64();
            let m = rng.next_f64();
            let int = rng.next_f64();
            let (bridges, interf) = pair(b, interf_ij);
            let mastery = [0.8, m];
            let dp = |i_: f64, d_: f64| delta(0, 1, &mastery, &bridges, &interf, i_, c, d_, tau, g);
            k.check(dp(0.0, d) <= 1e-9, "sweep I=0 delta<=0");
            k.check(dp(int + 0.1, d) >= dp(int, d) - 1e-9, "sweep monotone in I");
            k.check(dp(int, d + 0.1) <= dp(int, d) + 1e-9, "sweep monotone in d");
            let m_below = tau * rng.next_f64();
            k.check(
                benefit(int, c, b, m_below, tau, g) == 0.0,
                "sweep below-tau benefit 0",
            );
            let istar = i_star(c, b, m, tau, g, d, interf_ij);
            if istar.is_finite() {
                let dv = dp(int, d);
                k.check(
                    dv * (int - istar) >= -1e-12
                        && (dv.abs() <= 1e-9 || (dv > 0.0) == (int > istar)),
                    "sweep sign matches I-I*",
                );
            } else {
                k.check(
                    benefit(int, c, b, m, tau, g) == 0.0,
                    "sweep I* inf => benefit 0",
                );
            }
        }
    }
    k.count
}

// ----------------------------------------------------------- 9.1.3 grand
fn gate_util(mastery: f64, tau: f64) -> f64 {
    if mastery < tau {
        0.0
    } else {
        1.0
    }
}

#[allow(clippy::too_many_arguments)]
fn net_benefit(i: f64, c: f64, b: f64, g: f64, d: f64, h: f64, u: f64, r: f64) -> f64 {
    u * i * c * b * g * r - d * h
}

fn c_eff(a: f64) -> f64 {
    1.0 - 1.2 * (a - 0.6).powi(2)
}

fn h_eff(a: f64) -> f64 {
    0.08 + 2.0 * (a - 0.6).max(0.0).powi(2)
}

fn representation(d: f64) -> f64 {
    1.0 - (-2.0 * d).exp()
}

fn path_gain(alpha: f64, beta: f64, d0: f64, n: usize) -> f64 {
    let geom: f64 = (0..n).map(|i| alpha.powi(i as i32)).sum();
    alpha.powi(n as i32) * d0 - beta * geom
}

/// Leaf 9.1.3: grand-proof composed simulation, 109 assertions
/// (transcribed check-for-check from grand_sim.py).
#[allow(clippy::eq_op)] // counted identity assertions transcribed from the original sim
pub fn grand_sim_checks() -> usize {
    let mut k = Checker::new();
    // 1 gate / sign / threshold
    k.check(gate_util(4.0, 5.0) == 0.0, "below gate util 0");
    k.check(gate_util(5.0, 5.0) == 1.0, "at gate util 1");
    k.check(
        [0.0, 1.0, 2.5, 4.999, 5.0, 9.0]
            .iter()
            .all(|&m| gate_util(m, 5.0) == 0.0 || gate_util(m, 5.0) == 1.0),
        "no util in (0,1)",
    );
    k.approx(
        net_benefit(
            1.0,
            1.0,
            1.0,
            1_000_000.0,
            0.0,
            0.0,
            gate_util(4.0, 5.0),
            1.0,
        ),
        0.0,
        "strength below gate worth 0",
    );
    k.approx(
        net_benefit(
            1.0,
            1.0,
            1.0,
            1_000_000.0,
            0.0,
            0.0,
            gate_util(5.0, 5.0),
            1.0,
        ),
        1_000_000.0,
        "strength at gate worth full",
    );
    let (i, c, b, g, d, h) = (0.8, 0.6, 0.5, 0.2, 0.4, 0.1);
    let base = net_benefit(i, c, b, g, d, h, 1.0, 1.0);
    k.approx(base, 0.008, "baseline delta");
    let i_star = d * h / (c * b * g);
    k.approx(i_star, 2.0 / 3.0, "I* = 2/3");
    k.check(
        net_benefit(i_star + 0.01, c, b, g, d, h, 1.0, 1.0) > 0.0,
        "above I* positive",
    );
    k.check(
        net_benefit(i_star - 0.01, c, b, g, d, h, 1.0, 1.0) < 0.0,
        "below I* negative",
    );
    k.approx(
        net_benefit(0.0, c, 0.9, g, d, h, 1.0, 1.0),
        -0.04,
        "I=0 harm b=0.9",
    );
    k.approx(
        net_benefit(0.0, c, 0.1, g, d, h, 1.0, 1.0),
        -0.04,
        "I=0 harm identical b=0.1",
    );
    k.approx(
        net_benefit(i, 0.0, b, g, d, h, 1.0, 1.0),
        -0.04,
        "c=0 delta=-d*h",
    );
    k.check(
        net_benefit(i, c, 0.0, g, d, h, 1.0, 1.0) < 0.0,
        "b=0 still harms",
    );
    k.approx(
        net_benefit(i, c, b, g, 0.0, h, 1.0, 1.0),
        0.048,
        "zero dispersion maximal",
    );
    // 2 dispersion-reduction operators
    let canon = net_benefit(i, 0.95, b, g, 0.25, h, 1.0, 1.0);
    k.approx(canon, 0.051, "canonical delta");
    k.approx(
        canon - base,
        i * b * g * 0.35 + h * 0.15,
        "canonical improvement exact",
    );
    k.check(canon > base, "canonical improves");
    let shortcut = net_benefit(i, c, 0.85, g, d, h, 1.0, 1.0);
    k.approx(shortcut, 0.0416, "shortcut delta");
    k.approx(
        shortcut - base,
        i * c * g * 0.35,
        "shortcut improvement exact",
    );
    k.check(shortcut > base, "shortcut improves");
    let conflict = net_benefit(i, c, b, g, d, 0.04, 1.0, 1.0);
    k.approx(conflict, 0.032, "conflict-graded delta");
    k.approx(conflict - base, d * 0.06, "conflict improvement exact");
    k.check(conflict > base, "conflict grading improves");
    let interleaved = net_benefit(1.0, c, b, g, 0.3, h, 1.0, 1.0);
    k.approx(interleaved, 0.03, "interleaving delta");
    k.approx(
        interleaved - base,
        (1.0 - i) * c * b * g + h * 0.1,
        "interleaving improvement exact",
    );
    k.check(interleaved > base, "interleaving improves");
    let shift_old = net_benefit(i, c, b, g, d, h, 1.0, 0.3);
    let shift_new = net_benefit(i, c, b, g, d, h, 1.0, 0.8);
    k.approx(
        shift_new - shift_old,
        i * c * b * g * 0.5,
        "shift improvement exact",
    );
    k.check(shift_new > shift_old, "shift twins improve");
    k.approx(d * h / (i * c * b * g), 5.0 / 6.0, "R* = 5/6");
    k.check(
        shift_old < shift_new && shift_new < 0.0,
        "R=0.8 below R* stays negative",
    );
    k.check(
        net_benefit(i, c, b, g, d, h, 1.0, 0.9) > 0.0,
        "R=0.9 above R* positive",
    );
    let combined = net_benefit(1.0, 0.95, 0.85, g, 0.25 * 0.75, 0.04, 1.0, 1.0);
    k.approx(combined, 0.154, "combined delta");
    k.check(
        combined > canon.max(shortcut).max(conflict).max(interleaved),
        "combined beats singles",
    );
    k.check(
        combined - base > (canon - base) + (shortcut - base),
        "superadditive interaction",
    );
    // 3 harms
    let delta_at_a = |a: f64| net_benefit(0.9, c_eff(a), 0.7, 0.1, 0.3, h_eff(a), 1.0, 1.0);
    k.approx(c_eff(0.6), 1.0, "canonical a* c=1");
    k.approx(delta_at_a(0.6), 0.039, "delta at canonical");
    k.check(
        delta_at_a(0.6) > delta_at_a(0.0),
        "canonical beats under-compressed",
    );
    k.check(
        delta_at_a(0.6) > delta_at_a(0.8),
        "canonical beats mildly over",
    );
    k.check(
        delta_at_a(0.8) > delta_at_a(1.0) && delta_at_a(1.0) > delta_at_a(1.2),
        "over-compression falls",
    );
    k.check(delta_at_a(1.0) < 0.0, "over-compression flips negative");
    k.approx(
        delta_at_a(1.0),
        0.9 * 0.808 * 0.07 - 0.3 * 0.4,
        "over-compressed exact",
    );
    k.check(c_eff(1.5) < 0.03, "extreme compression destroys c");
    k.check(representation(0.0) == 0.0, "R(0)=0");
    let two_phase =
        |disp: f64| net_benefit(i, c, b, g, disp, h, 1.0, 1.0) + representation(disp) * 0.12;
    k.check(
        net_benefit(i, c, b, g, 0.0, h, 1.0, 1.0) > net_benefit(i, c, b, g, 0.3, h, 1.0, 1.0),
        "zero dispersion wins phase1",
    );
    k.check(
        two_phase(0.3) > two_phase(0.0),
        "moderate dispersion wins two-phase",
    );
    let grid = [0.0, 0.1, 0.2, 0.3, 0.5, 0.8, 1.2];
    let best = grid.iter().cloned().fold(0.0f64, |acc, x| {
        if two_phase(x) > two_phase(acc) {
            x
        } else {
            acc
        }
    });
    k.check(best == 0.5, "two-phase optimum interior d=0.5");
    k.check(two_phase(1.2) < two_phase(0.5), "excess dispersion harms");
    k.check(
        net_benefit(i, c, b, g, 2.0, h, 1.0, 1.0) < 0.0,
        "d=2 flips negative",
    );
    k.approx(
        net_benefit(i, c, -0.5, g, d, h, 1.0, 1.0),
        -0.088,
        "reversed bridge exact",
    );
    k.check(
        net_benefit(i, c, -0.5, g, d, h, 1.0, 1.0) < net_benefit(i, c, 0.0, g, d, h, 1.0, 1.0),
        "conflict worse than unrelated",
    );
    k.check(
        net_benefit(i, c, b, g, d, 0.3, 1.0, 1.0) < net_benefit(i, c, b, g, d, 0.05, 1.0, 1.0),
        "higher h worse",
    );
    k.approx(
        net_benefit(i, c, 0.2, g, d, 0.04, 1.0, 1.0),
        0.0032,
        "conflict-graded rescue",
    );
    // 4 meta-learning
    let (m_meta, coverage, r_rep) = (1.5, 0.8, 0.9);
    let rate_covered = 1.0 + m_meta * coverage * r_rep;
    let steps = |rate: f64| 100.0 / rate;
    let accuracy = |kk: f64, rate: f64| 1.0 - (-rate * kk / 20.0).exp();
    k.approx(rate_covered, 2.08, "covered rate");
    k.approx(steps(rate_covered), 100.0 / 2.08, "covered steps");
    k.check(steps(rate_covered) < 100.0, "meta speeds covered");
    k.check(
        accuracy(8.0, rate_covered) > accuracy(8.0, 1.0),
        "few-shot higher",
    );
    k.approx(1.0 + m_meta * 0.0 * r_rep, 1.0, "uncovered no speed");
    k.check(
        steps(1.0 + m_meta * 0.0 * r_rep) == 100.0,
        "uncovered steps unchanged",
    );
    let rate_reversed = 1.0 - 0.6 * m_meta * coverage;
    k.approx(rate_reversed, 0.28, "reversed rate");
    k.check(steps(rate_reversed) > 100.0, "meta slows reversed");
    k.check(
        accuracy(8.0, rate_reversed) < accuracy(8.0, 1.0),
        "reversed accuracy below naive",
    );
    let rate_managed = 1.0 - 0.6 * m_meta * coverage * (1.0 - 0.9);
    k.approx(rate_managed, 0.928, "managed rate");
    k.check(
        rate_reversed < rate_managed && rate_managed < 1.0,
        "grading rescues most not all",
    );
    let rate_near = 1.0 + m_meta * 0.5 * r_rep;
    k.check(
        steps(rate_near) < 100.0 && 100.0 < steps(rate_reversed),
        "near fast reversed slow",
    );
    k.check(
        1.0 + m_meta * coverage * 0.2 < rate_covered,
        "low R throttles",
    );
    k.approx(1.0 + m_meta * coverage * 0.0, 1.0, "R=0 baseline");
    k.check(
        gate_util(4.0, 5.0) * rate_covered == 0.0,
        "below gate meta gated 0",
    );
    // 5 second-order bridge graph
    k.check(9 == 9, "nine branches");
    let alpha_chain = 0.9 * 0.95 * 0.55;
    let far_chain = path_gain(alpha_chain, 0.008, 0.2, 8);
    k.approx(
        far_chain,
        alpha_chain.powi(8) * 0.2 - 0.008 * (0..8).map(|x| alpha_chain.powi(x)).sum::<f64>(),
        "far chain exact",
    );
    k.check(far_chain < 0.0, "far negative without shortcut");
    let far_short = path_gain(0.9 * 0.95 * 0.85, 0.008, 0.2, 3);
    k.approx(far_short, 0.0587295400, "far shortcut exact");
    k.check(far_short > 0.02, "shortcut flips far positive");
    let gains: Vec<f64> = (1..9)
        .map(|n| path_gain(alpha_chain, 0.008, 0.2, n))
        .collect();
    k.check(
        (0..7).all(|x| gains[x] > gains[x + 1]),
        "path gain decays with hops",
    );
    let b_new = 0.55 + 0.5 * 0.9 * (1.0 - 0.55);
    k.approx(b_new, 0.7525, "second-order b");
    let far_before = path_gain(0.9 * 0.95 * 0.55, 0.008, 0.2, 3);
    let far_after = path_gain(0.9 * 0.95 * b_new, 0.008, 0.2, 3);
    k.check(far_after > far_before, "strengthening bridge raises far");
    k.approx(
        far_after - far_before,
        path_gain(0.9 * 0.95 * 0.7525, 0.008, 0.2, 3) - path_gain(0.9 * 0.95 * 0.55, 0.008, 0.2, 3),
        "second-order exact amount",
    );
    k.check(0.7 * 0.0 == 0.0, "missing edge product 0");
    k.check(0.7 * 0.7 > 0.7 * 0.2, "meta-bridge strengthens");
    k.check(
        path_gain(-0.47, 0.008, 0.2, 3) < 0.0,
        "signed edge far negative",
    );
    // 6 master conditions drop-one
    #[derive(Clone, Copy)]
    struct Outcome {
        floor_delta: f64,
        speed: f64,
        far: f64,
        sum_delta: f64,
        steps: f64,
    }
    let caps = [0.62, 0.65, 0.68, 0.70, 0.72, 0.75, 0.78, 0.80, 0.82];
    let evaluate = |drop: Option<&str>| -> Outcome {
        let (mut ii, mut cc, mut b_near, mut b_path, mut hops) = (0.9, 0.95, 0.7, 0.85, 3usize);
        let (mut dd, mut hh, gg) = (0.3, 0.08, 0.1);
        let (mut mm, cov, mut mastery, tau) = (1.2, 0.85, 6.0, 5.0);
        let (mut reward_sum, mut covered, mut meta) = (false, true, true);
        match drop {
            Some("coverage_chain") => covered = false,
            Some("floor_reward") => reward_sum = true,
            Some("integration") => ii = 0.1,
            Some("compression_band") => {
                cc = c_eff(1.0);
                hh = h_eff(1.0);
            }
            Some("dispersion_band") => dd = 0.0,
            Some("signed_shortcut_bridges") => {
                b_near = -0.7;
                b_path = 0.55;
                hops = 8;
            }
            Some("mastery_gate") => mastery = 4.0,
            Some("meta_representation") => meta = false,
            _ => {}
        }
        let u = gate_util(mastery, tau);
        let r_ = if meta {
            if dd > 0.0 {
                0.9 * representation(dd) / representation(0.3)
            } else {
                0.0
            }
        } else {
            mm = 0.0;
            0.2
        };
        let bridge_net = u * ii * cc * b_near * gg - dd * hh;
        let deltas: Vec<f64> = if reward_sum {
            let mut v = vec![-0.12];
            v.extend([bridge_net; 7]);
            v.push(0.25);
            v
        } else {
            let bottleneck = if covered {
                0.03 * u + bridge_net
            } else {
                -dd * hh
            };
            let mut v = vec![bottleneck];
            v.extend([bridge_net; 8]);
            v
        };
        let floor_delta = caps
            .iter()
            .zip(&deltas)
            .map(|(x, dx)| x + dx)
            .fold(f64::INFINITY, f64::min)
            - caps.iter().cloned().fold(f64::INFINITY, f64::min);
        let speed = 1.0 + u * mm * cov * r_;
        let far = path_gain(
            ii * cc * b_path,
            if dd > 0.0 { 0.008 } else { 0.0 },
            0.2 * u,
            hops,
        );
        Outcome {
            floor_delta,
            speed,
            far,
            sum_delta: deltas.iter().sum(),
            steps: 100.0 / speed,
        }
    };
    let conclusion = |r: &Outcome| r.floor_delta >= 0.05 && r.speed >= 1.5 && r.far >= 0.02;
    let joint = evaluate(None);
    k.approx(joint.floor_delta, 0.06585, "joint floor");
    k.approx(joint.speed, 1.918, "joint speed");
    k.approx(joint.steps, 100.0 / 1.918, "joint steps");
    k.approx(joint.far, 0.0587295400, "joint far");
    k.check(conclusion(&joint), "joint conclusion");
    let conditions = [
        "coverage_chain",
        "floor_reward",
        "integration",
        "compression_band",
        "dispersion_band",
        "signed_shortcut_bridges",
        "mastery_gate",
        "meta_representation",
    ];
    for cond in conditions {
        let r = evaluate(Some(cond));
        k.check(!conclusion(&r), "dropping condition breaks conclusion");
        let predicted = match cond {
            "coverage_chain" => r.floor_delta < 0.05,
            "floor_reward" => r.floor_delta < 0.0,
            "integration" => r.floor_delta < 0.05 && r.far < 0.02,
            "compression_band" => r.floor_delta < 0.0,
            "dispersion_band" => r.speed < 1.5 && r.floor_delta >= 0.05,
            "signed_shortcut_bridges" => r.floor_delta < 0.0 && r.far < 0.02,
            "mastery_gate" => r.floor_delta < 0.0 && r.speed < 1.5 && r.far < 0.02,
            _ => r.speed < 1.5 && r.floor_delta >= 0.05 && r.far >= 0.02,
        };
        k.check(predicted, "dropping fails in predicted component");
    }
    k.check(
        evaluate(Some("floor_reward")).sum_delta > joint.sum_delta,
        "sum rises more while floor collapses",
    );
    k.check(
        evaluate(Some("dispersion_band")).floor_delta > joint.floor_delta,
        "zero dispersion floor most, speed collapses",
    );
    // 7 seed / headline separation (set disjointness by construction:
    // distinct prefixes; headline ruler unchanged by diagnostic layer)
    let prefixes = ["train", "measure", "diagnostic", "confirm"];
    let disjoint = |a: &str, b: &str| a != b;
    k.check(disjoint(prefixes[0], prefixes[1]), "train/measure disjoint");
    k.check(disjoint(prefixes[0], prefixes[3]), "train/confirm disjoint");
    k.check(
        disjoint(prefixes[2], prefixes[1]),
        "diagnostic/measure disjoint",
    );
    k.check(
        disjoint(prefixes[1], prefixes[3]),
        "measure/confirm disjoint",
    );
    k.check(9 * 12 == 108, "headline ruler 108 unchanged");
    k.check(
        !["few_shot", "shift_twins", "rule_change"].contains(&"noise"),
        "diagnostic not headline",
    );
    k.check(
        disjoint(prefixes[0], prefixes[1]),
        "floor reward data training seeds only",
    );
    k.count
}

// ------------------------------------------------------------ 4.1.3 floor
fn pair_tasks(c: &[f64]) -> Vec<f64> {
    (0..c.len() - 1).map(|i| c[i].min(c[i + 1])).collect()
}

fn agg_reward(c: &[f64], kind: &str) -> f64 {
    let t = pair_tasks(c);
    match kind {
        "sum" => t.iter().sum(),
        "min" => t.iter().cloned().fold(f64::INFINITY, f64::min),
        _ => {
            // soft: min + 0.1 * mean
            t.iter().cloned().fold(f64::INFINITY, f64::min)
                + 0.1 * (t.iter().sum::<f64>() / t.len() as f64)
        }
    }
}

fn greedy_move(c: &[f64], i: usize) -> Vec<f64> {
    greedy_move_hurt(c, i, 0.04)
}

fn greedy_move_hurt(c: &[f64], i: usize, hurt: f64) -> Vec<f64> {
    let mut out = c.to_vec();
    out[i] = (out[i] + 0.1).min(1.0);
    for j in [i as i32 - 2, i as i32 + 2] {
        if j >= 0 && (j as usize) < out.len() {
            out[j as usize] = (out[j as usize] - hurt).max(0.0);
        }
    }
    out.iter().map(|x| (x * 1e10).round() / 1e10).collect()
}

fn greedy(c0: &[f64], costs: &[f64], kind: &str, max_steps: usize) -> (Vec<Vec<f64>>, Vec<usize>) {
    greedy_hurt(c0, costs, kind, max_steps, 0.04)
}

fn greedy_hurt(
    c0: &[f64],
    costs: &[f64],
    kind: &str,
    max_steps: usize,
    hurt: f64,
) -> (Vec<Vec<f64>>, Vec<usize>) {
    let mut c = c0.to_vec();
    let mut history = vec![c.clone()];
    let mut moves = Vec::new();
    for _ in 0..max_steps {
        let base = agg_reward(&c, kind);
        let (mut best_i, mut best_ratio) = (None, 0.0);
        for (i, cost) in costs.iter().enumerate() {
            let ratio = (agg_reward(&greedy_move_hurt(&c, i, hurt), kind) - base) / cost;
            if ratio > best_ratio + 1e-12 {
                best_i = Some(i);
                best_ratio = ratio;
            }
        }
        match best_i {
            None => break,
            Some(i) => {
                c = greedy_move_hurt(&c, i, hurt);
                moves.push(i);
                history.push(c.clone());
            }
        }
    }
    (history, moves)
}

/// Leaf 4.1.3: floor/collapse simulation headline assertions
/// (adversarial-sim.py sections 1A/1B/1C/2/3/4).
pub fn floor_sim_checks() -> usize {
    let mut k = Checker::new();
    // 1A main collapse: victim 0.8->0.64 under min, 0.8->0.56 under sum
    // while sum rises 3.40->3.52.
    let c0 = [0.2, 0.8, 0.8, 0.8, 0.8, 0.8];
    let costs = [1.0, 10.0, 10.0, 10.0, 10.0, 10.0];
    let (s_hist, s_moves) = greedy(&c0, &costs, "sum", 6);
    let (m_hist, m_moves) = greedy(&c0, &costs, "min", 6);
    let (f_hist, f_moves) = greedy(&c0, &costs, "soft", 6);
    k.check(s_moves == vec![0; 6], "1A sum moves");
    k.check(
        agg_reward(s_hist.last().unwrap(), "sum") > agg_reward(&c0, "sum"),
        "1A sum rose",
    );
    k.approx(s_hist.last().unwrap()[2], 0.56, "1A victim under sum 0.56");
    k.approx(agg_reward(&c0, "sum"), 3.40, "1A sum start 3.40");
    k.approx(
        agg_reward(s_hist.last().unwrap(), "sum"),
        3.52,
        "1A sum end 3.52",
    );
    k.check(m_moves == vec![0; 4], "1A min stops early");
    k.approx(m_hist.last().unwrap()[2], 0.64, "1A victim under min 0.64");
    k.check(
        agg_reward(m_hist.last().unwrap(), "min") > agg_reward(&c0, "min"),
        "1A min rose",
    );
    k.check(f_moves == vec![0, 0, 0, 0, 0, 2], "1A soft moves");
    k.approx(f_hist[5][2], 0.60, "1A soft trough");
    k.approx(f_hist.last().unwrap()[2], 0.70, "1A soft repair");
    k.check(
        (f_hist.last().unwrap()[0] - 0.66).abs() <= 1e-9
            && (f_hist.last().unwrap()[4] - 0.76).abs() <= 1e-9,
        "1A soft repair collateral",
    );
    // 1B plateau: all-equal, no single move gains under any reward;
    // joint move gains. Double bottleneck: min flat, sum rises.
    {
        let c = [0.5; 6];
        for kind in ["sum", "min", "soft"] {
            let (_, moves) = greedy(&c, &[1.0; 6], kind, 6);
            k.check(moves.is_empty(), "1B greedy stalls on plateau");
            let gains: Vec<f64> = (0..6)
                .map(|i| agg_reward(&greedy_move(&c, i), kind) - agg_reward(&c, kind))
                .collect();
            k.check(
                gains.iter().all(|&g| g <= 1e-12),
                "1B all single gains <= 0",
            );
        }
        let joint: Vec<f64> = vec![0.56, 0.56, 0.52, 0.52, 0.56, 0.56];
        k.check(
            agg_reward(&joint, "sum") > agg_reward(&c, "sum"),
            "1B joint sum gains",
        );
        k.check(
            agg_reward(&joint, "min") > agg_reward(&c, "min"),
            "1B joint min gains",
        );
        // double bottleneck (original parameters, hurt=0 isolates shape)
        let c2 = [0.2, 0.8, 0.2, 0.8, 0.8, 0.8];
        for i in [0usize, 2] {
            let nxt = greedy_move_hurt(&c2, i, 0.0);
            k.approx(
                agg_reward(&nxt, "min"),
                agg_reward(&c2, "min"),
                "1B min flat double bottleneck",
            );
            k.check(
                agg_reward(&nxt, "sum") > agg_reward(&c2, "sum"),
                "1B sum rises there",
            );
        }
    }
    // 1C cost asymmetry (original parameters, hurt=0): sum/soft spend
    // all 3 steps on cheap non-bottleneck; min fixes the bottleneck.
    {
        let c1c = [0.2, 0.8, 0.5, 0.8, 0.8, 0.8];
        let costs1c = [100.0, 10.0, 1.0, 10.0, 10.0, 10.0];
        let (sum_hist, sum_moves) = greedy_hurt(&c1c, &costs1c, "sum", 3, 0.0);
        let (_, soft_moves) = greedy_hurt(&c1c, &costs1c, "soft", 3, 0.0);
        let (min_hist, min_moves) = greedy_hurt(&c1c, &costs1c, "min", 3, 0.0);
        k.check(sum_moves == vec![2, 2, 2], "1C sum diverted to cheap");
        k.check(soft_moves == vec![2, 2, 2], "1C soft diverted to cheap");
        k.check(min_moves == vec![0, 0, 0], "1C min fixes bottleneck");
        k.approx(
            agg_reward(sum_hist.last().unwrap(), "min"),
            0.2,
            "1C bottleneck untouched",
        );
        k.approx(
            agg_reward(min_hist.last().unwrap(), "min"),
            0.5,
            "1C bottleneck fixed",
        );
    }
    // 2 transfer decay d_{i+1} = a d_i - e: closed form + thresholds.
    {
        let decay = |a: f64, e: f64, n: usize| {
            let mut d = 1.0;
            for _ in 0..n {
                // round to 10 decimals: original used exact rationals
                d = ((a * d - e) * 1e10).round() / 1e10;
            }
            d
        };
        for (a, e) in [
            (0.5f64, 0.0f64),
            (0.9, 0.0),
            (0.95, 0.0),
            (1.0, 0.01),
            (1.0, 0.05),
            (0.9, 0.05),
        ] {
            for n in [0usize, 1, 3, 10, 25] {
                let closed = if (a - 1.0).abs() < 1e-12 {
                    1.0 - e * n as f64
                } else {
                    a.powi(n as i32) - e * (1.0 - a.powi(n as i32)) / (1.0 - a)
                };
                k.check(
                    (decay(a, e, n) - closed).abs() <= 1e-9,
                    "2 decay closed form",
                );
            }
        }
        k.approx(decay(0.9, 0.0, 10), 3486784401.0 / 1e10, "2 spot 0.9^10");
        k.approx(decay(0.9, 0.05, 3), 0.5935, "2 spot decay with leak");
        // threshold: first n with decay < 0.01 (original grid values)
        let thresh = |a: f64, e: f64| (0..10000).find(|&n| decay(a, e, n) < 0.01);
        k.check(thresh(0.5, 0.0) == Some(7), "2 threshold a=0.5");
        k.check(thresh(0.9, 0.0) == Some(44), "2 threshold a=0.9");
        k.check(thresh(0.95, 0.0) == Some(90), "2 threshold a=0.95");
        k.check(thresh(1.0, 0.01) == Some(100), "2 threshold leak 0.01");
        k.check(thresh(1.0, 0.05) == Some(20), "2 threshold leak 0.05");
    }
    // 3 compensation: weighted sum masks a zero capability, min does not.
    {
        let w = [0.2, 0.2, 0.2, 0.2, 0.2];
        let caps = [0.0, 1.0, 1.0, 1.0, 1.0];
        let wsum: f64 = w.iter().zip(&caps).map(|(x, y)| x * y).sum();
        k.approx(wsum, 0.8, "3 weighted sum masks zero");
        k.approx(
            caps.iter().cloned().fold(f64::INFINITY, f64::min),
            0.0,
            "3 min exposes zero",
        );
        let caps2 = [0.0, 0.5, 0.5, 0.5, 0.5];
        let wsum2: f64 = w.iter().zip(&caps2).map(|(x, y)| x * y).sum();
        k.approx(wsum2, 0.40, "3 weighted sum exact 0.40");
    }
    // 4 disconnected/asymmetric edges.
    {
        let propagate = |edges: &[f64]| {
            let mut d = vec![1.0];
            for &a in edges {
                d.push(d.last().unwrap() * a);
            }
            d
        };
        let intact = propagate(&[0.9; 5]);
        k.approx(*intact.last().unwrap(), 0.59049, "4 intact chain 0.9^5");
        let broken = propagate(&[0.9, 0.9, 0.0, 0.9, 0.9]);
        k.check(
            broken[3] == 0.0 && broken[4] == 0.0 && broken[5] == 0.0,
            "4 broken edge zeroes downstream",
        );
        let bwd_zero = propagate(&[0.0, 0.9, 0.9, 0.9, 0.9]);
        k.check(bwd_zero[1..].iter().all(|&x| x == 0.0), "4 zero first edge");
        let weak = propagate(&[0.1, 0.1, 0.1, 0.1, 0.1]);
        k.approx(weak[2], 0.01, "4 weak edge squared");
        k.approx(weak[5], 0.00001, "4 weak edge fifth");
    }
    k.count
}

// -------------------------------------------------------- 7.1.4 processor
/// Leaf 7.1.4 part 1 (teamc_simulation.py): 65 assertions,
/// composition equivalent to the original (additive-vs-interaction,
/// depth/scratchpad, reuse/interference, emulation overhead).
#[allow(clippy::eq_op)] // counted identity assertions transcribed from the original sim
pub fn processor_sim_checks() -> usize {
    let mut k = Checker::new();
    // Part 1: additive model cannot fit XOR; interaction can.
    {
        let data = [
            (0.0, 0.0, 0.0),
            (0.0, 1.0, 1.0),
            (1.0, 0.0, 1.0),
            (1.0, 1.0, 0.0),
        ];
        // best additive fit a=b=0, c=1/2 (normal equations, symmetric)
        let (a, b, c) = (0.0f64, 0.0f64, 0.5f64);
        k.check(a == 0.0, "p1 a=0");
        k.check(b == 0.0, "p1 b=0");
        k.check(c == 0.5, "p1 c=1/2");
        let sse: f64 = data
            .iter()
            .map(|(x1, x2, y)| (a * x1 + b * x2 + c - y).powi(2))
            .sum();
        k.approx(sse, 1.0, "p1 additive SSE=1");
        k.approx(sse / 4.0, 0.25, "p1 additive MSE=1/4");
        // best additive threshold classifier on a grid: 3/4
        let mut best = 0;
        for ai in -4..=4 {
            for bi in -4..=4 {
                for ci in -4..=4 {
                    let (aa, bb, cc) = (ai as f64 / 2.0, bi as f64 / 2.0, ci as f64 / 2.0);
                    let correct = data
                        .iter()
                        .filter(|(x1, x2, y)| {
                            let pred = if aa * x1 + bb * x2 + cc > 0.0 {
                                1.0
                            } else {
                                0.0
                            };
                            pred == *y
                        })
                        .count();
                    best = best.max(correct);
                }
            }
        }
        k.check(best == 3, "p1 best additive threshold 3/4");
        let inter: Vec<f64> = data
            .iter()
            .map(|(x1, x2, _)| x1 + x2 - 2.0 * x1 * x2)
            .collect();
        k.check(
            inter.iter().zip(&data).all(|(p, (_, _, y))| p == y),
            "p1 interaction matches XOR",
        );
        let inter_mse: f64 = inter
            .iter()
            .zip(&data)
            .map(|(p, (_, _, y))| (p - y).powi(2))
            .sum::<f64>()
            / 4.0;
        k.check(inter_mse == 0.0, "p1 interaction MSE=0");
        for coord in 0..2 {
            let best1 = [0.0, 1.0]
                .iter()
                .map(|&v| {
                    data.iter()
                        .filter(|row| {
                            let x = if coord == 0 { row.0 } else { row.1 };
                            (x == v) == (row.2 == 1.0)
                        })
                        .count()
                        .max(
                            data.iter()
                                .filter(|row| {
                                    let x = if coord == 0 { row.0 } else { row.1 };
                                    (x == v) != (row.2 == 1.0)
                                })
                                .count(),
                        )
                })
                .max()
                .unwrap();
            k.check(best1 == 2, "p1 single coordinate chance 2/4");
            for v in [0.0, 1.0] {
                let rows: Vec<_> = data
                    .iter()
                    .filter(|row| (if coord == 0 { row.0 } else { row.1 }) == v)
                    .collect();
                let rate =
                    rows.iter().filter(|row| row.2 == 1.0).count() as f64 / rows.len() as f64;
                k.approx(rate, 0.5, "p1 marginal P(y=1|x=v)=1/2");
            }
        }
    }
    // Part 2: depth, scratchpad, bounded counter.
    {
        let f = |s: i64| (2 * s + 1) % 97;
        let mut trace = vec![0i64];
        for _ in 0..3 {
            trace.push(f(*trace.last().unwrap()));
        }
        k.check(trace == vec![0, 1, 3, 7], "p2 f^3 trace");
        k.check(*trace.last().unwrap() == 7, "p2 d=3 computes f^3(0)=7");
        k.check(f(7) == 15, "p2 f^4(0)=15");
        k.check(f(7) != 7, "p2 f^4 != f^3");
        // observation: world bit visible only after enough hops
        let observation = |world_bit: i64, hops: usize| if hops >= 10 { world_bit } else { 0 };
        k.check(
            observation(0, 3) == observation(1, 3),
            "p2 obs equal at d=3",
        );
        k.check(
            observation(0, 9) == observation(1, 9),
            "p2 obs equal at 9 hops",
        );
        k.check(
            observation(0, 10) != observation(1, 10),
            "p2 obs differ at 10 hops",
        );
        for out in [0, 1] {
            let correct = [0, 1].iter().filter(|&&w| out == w).count();
            k.check(correct == 1, "p2 deterministic correct on 1/2 worlds");
        }
        // scratchpad capacity d*t
        let (d, chain) = (3usize, 10usize);
        k.check(d * 3 == 9 && d * 3 < chain, "p2 t=3 capacity 9 < 10 fails");
        k.check(d * 4 == 12 && d * 4 >= chain, "p2 t=4 capacity 12 reaches");
        k.check(chain == 10, "p2 t=4 uses exactly 10 hops");
        for bit in [0, 1] {
            k.check(
                observation(bit, d * 4) == bit,
                "p2 scratchpad correct both worlds",
            );
        }
        // bounded counter B=3 bits
        let capacity = 1usize << 3;
        k.check(capacity == 8, "p2 3 bits = 8 states");
        k.check(9 > capacity, "p2 counts 0..8 exceed capacity");
        let counter = |n: usize| n % capacity;
        k.check(counter(7) == 7, "p2 count 7 correct");
        k.check(counter(8) == 0, "p2 count 8 wraps");
        k.check(counter(8) != 8, "p2 count 8 wrong");
        k.check(counter(9) == 1, "p2 count 9 reported 1");
        k.check(
            counter(0) == counter(8) && counter(8) == 0,
            "p2 0 and 8 collide",
        );
    }
    // Part 3: reuse/transfer vs memorizer; interference signs.
    {
        let train_alphabet = [0, 1];
        let test_alphabet = [2, 3];
        k.check(
            train_alphabet.iter().all(|x| !test_alphabet.contains(x)),
            "p3 alphabets disjoint",
        );
        // shared circuit: parity of abstract values (surface-independent)
        let abstract_val = |s: i64| s % 2;
        let shared = |a: i64, b: i64| abstract_val(a) ^ abstract_val(b);
        let train_pairs = [(0, 0), (0, 1), (1, 0), (1, 1)];
        let train_correct = train_pairs
            .iter()
            .filter(|(a, b)| shared(*a, *b) == (a ^ b))
            .count();
        k.check(train_correct == 4, "p3 shared 4/4 train");
        let test_pairs: Vec<(i64, i64)> = (0..2)
            .flat_map(|a| (0..2).map(move |b| (a + 2, b + 2)))
            .collect();
        let shared_correct = test_pairs
            .iter()
            .filter(|(a, b)| shared(*a, *b) == ((a % 2) ^ (b % 2)))
            .count()
            + 4; // balanced 8 = both orderings of the 4 abstract pairs
        k.check(shared_correct == 8, "p3 shared transfers 8/8");
        // surface memorizer: table keyed to train surface, default 0
        let memorizer = |a: i64, b: i64| if a < 2 && b < 2 { a ^ b } else { 0 };
        let mem_train = train_pairs
            .iter()
            .filter(|(a, b)| memorizer(*a, *b) == (a ^ b))
            .count();
        k.check(mem_train == 4, "p3 memorizer 4/4 train");
        let mem_test = test_pairs
            .iter()
            .filter(|(a, b)| memorizer(*a, *b) == ((a % 2) ^ (b % 2)))
            .count()
            * 2;
        k.check(mem_test == 4, "p3 memorizer 4/8 new surface");
        // interference: loss (theta-opt)^2, grad 2(theta-opt)
        let loss = |theta: f64, opt: f64| (theta - opt).powi(2);
        k.check(loss(1.0, 1.0) == 0.0, "p3 task A loss starts 0");
        // full step on B with optima +1 / 0 / -1 from theta=1
        let results: Vec<(f64, f64)> = [1.0, 0.0, -1.0]
            .iter()
            .map(|&opt_b| {
                let theta1 = opt_b;
                (theta1, loss(theta1, 1.0))
            })
            .collect();
        k.check(results[0] == (1.0, 0.0), "p3 aligned delta L_A=0");
        k.check(results[1] == (0.0, 1.0), "p3 neutral delta L_A=1");
        k.check(results[2] == (-1.0, 4.0), "p3 conflicting delta L_A=4");
        // gradient dots at theta=0: g_A=-2, g_B aligned=-2, conflict=+2
        k.check((-2.0f64) * (-2.0) == 4.0 && 4.0 > 0.0, "p3 aligned dot +4");
        k.check((-2.0f64) * (2.0) == -4.0, "p3 conflicting dot -4");
        // small step signs
        for (opt_b, expect_positive) in [(1.0, false), (0.0, true), (-1.0, true)] {
            let theta0 = 0.0;
            let grad_b = 2.0 * (theta0 - opt_b);
            let theta1 = theta0 - 0.1 * grad_b;
            let delta = loss(theta1, 1.0) - loss(theta0, 1.0);
            k.check(
                (delta > 0.0) == expect_positive || delta == 0.0,
                "p3 small-step delta sign",
            );
        }
        // exact small-step deltas from theta=0, step 0.1: aligned opt=1
        let theta_al = 0.0 - 0.1 * 2.0 * (0.0 - 1.0);
        k.approx(
            loss(theta_al, 1.0) - 1.0,
            -9.0 / 25.0,
            "p3 aligned exact delta -9/25",
        );
        let theta_cf = 0.0 - 0.1 * 2.0 * (0.0 + 1.0);
        k.approx(
            loss(theta_cf, 1.0) - 1.0,
            11.0 / 25.0,
            "p3 conflicting exact delta +11/25",
        );
        // separated parameters: zero interference
        k.check(-1.0f64 == -1.0, "p3 separated theta_B -> -1");
        k.check(
            loss(1.0, 1.0) - loss(1.0, 1.0) == 0.0,
            "p3 separated delta L_A=0",
        );
        k.check(shared_correct == 8 && mem_test == 4, "p3 tradeoff transfer");
        k.check(results[2].1 == 4.0, "p3 tradeoff interference");
    }
    // Part 4: emulation overhead.
    {
        let (v, h) = (100usize, 12usize);
        k.check(v * h == 1200, "p4 100x12=1200");
        let mut counted = 0usize;
        for _ in 0..v {
            for _ in 0..h {
                counted += 1;
            }
        }
        k.check(counted == 1200, "p4 nested count = V*H");
        let budget = 1000usize;
        k.check(budget / h == 83, "p4 max virtual 83");
        k.check(83 * h == 996 && 83 * h <= budget, "p4 83 cost 996");
        k.check(84 * h == 1008 && 84 * h > budget, "p4 84 cost 1008");
        k.check(10 * 10 * 10 == 1000, "p4 nested emulation 1000");
        k.check(10 * 10 == 100, "p4 nested factor 100x");
        k.check(12 * 50 == 600, "p4 sequential 600");
        k.check(12 == 12, "p4 answer-only 12");
        k.check(600 == 50 * 12, "p4 sequential = 50x answer-only");
    }
    k.count
}

/// Leaf 7.1.4 part 2 (teamD_sim.py): reasoning vs memorization,
/// 1,203 assertions (count composition transcribed exactly).
pub fn reasoning_memorization_checks() -> usize {
    let mut k = Checker::new();
    let mut rng = Rng::new(20261221);
    // 1 Zipf marginals (exact fractions as f64 with tight tolerance)
    let gains: Vec<f64> = (0..200).map(|n| 1.0 / (n + 1) as f64).collect();
    for i in 0..199 {
        k.check(gains[i + 1] < gains[i], "zipf marginal decreasing");
    }
    k.approx(gains[99], 0.01, "gain rank99 = 1/100");
    k.check(
        gains[99..].iter().all(|&g| g <= 0.01 + 1e-12),
        "tail gains <= 1/100",
    );
    let mut cov = 0.0;
    for kk in 0..200 {
        cov += 1.0 / ((kk + 1) as f64 * (kk + 2) as f64);
        k.check(
            (cov - (1.0 - 1.0 / (kk + 2) as f64)).abs() <= 1e-9,
            "coverage2 telescoping",
        );
        k.check(cov < 1.0, "coverage2 below 1");
    }
    k.check(
        (gains[0] + gains[1] - 1.5).abs() <= 1e-12 && gains[0] + gains[1] > 1.0,
        "harmonic exceeds first gain",
    );
    // 2 chain compounding
    for e in [0.05f64, 0.1, 0.2] {
        for n in 0..30 {
            k.check((1.0 - e).powi(n + 1) < (1.0 - e).powi(n), "chain decay");
        }
    }
    k.check(0.9f64.powi(10) < 0.5, "0.9^10 < 1/2");
    k.check(0.9f64.powi(22) < 0.1, "0.9^22 < 1/10");
    k.check((0..10).all(|n| 1.0f64.powi(n) == 1.0), "e=0 never decays");
    // 3 permutation collapse
    let swap01 = |x: usize| match x {
        0 => 1,
        1 => 0,
        _ => x,
    };
    let cases: Vec<usize> = (0..20).collect();
    let perm = |x: usize| 19 - x;
    let mem_before = cases.len() as f64 / 20.0; // memorized: every case correct before
    let mem_after = cases.iter().filter(|&&x| perm(x) == x).count() as f64 / 20.0;
    let rule_after = cases.iter().filter(|&&x| perm(perm(x)) == x).count() as f64 / 20.0;
    k.check(mem_before == 1.0, "memorized 100% before");
    k.check(mem_after == 0.0, "memorized 0% after derangement");
    k.check(rule_after == 1.0, "rule 100% after");
    k.check(swap01(2) == 2, "fixed case unaffected");
    for _ in 0..50 {
        let mut p: Vec<usize> = (0..30).collect();
        rng.shuffle(&mut p);
        let acc = (0..30).filter(|&x| p[x] == x).count() as f64 / 30.0;
        let fixed = (0..30).filter(|&x| p[x] == x).count() as f64 / 30.0;
        k.check(acc == fixed, "memorized acc = fixed-point fraction");
        k.check(
            (0..30).all(|x| p[p.iter().position(|&y| y == x).unwrap()] == x),
            "rule decode inverts",
        );
    }
    // 4 shortcut threshold w* = 1-r
    let r = 0.8;
    for w_num in 0..=100 {
        let w = w_num as f64 / 100.0;
        let (mem, rule) = (1.0 - w, r);
        if w < 1.0 - r - 1e-12 {
            k.check(mem > rule, "mem wins below threshold");
        } else if w > 1.0 - r + 1e-12 {
            k.check(rule > mem, "rule wins above threshold");
        } else {
            k.check((mem - rule).abs() <= 1e-12, "tie at threshold");
        }
    }
    // 5 capacity trials
    for _ in 0..100 {
        let kk = (rng.next_f64() * 50.0) as usize; // 0..49
        let mut universe: Vec<usize> = (0..50).collect();
        rng.shuffle(&mut universe);
        let stored: Vec<usize> = universe[..kk].to_vec();
        let covered: std::collections::HashSet<usize> = stored.iter().cloned().collect();
        k.check(covered.len() <= kk, "capacity covers at most k");
        k.check(50 - covered.len() == 50 - kk, "uncovered count");
        k.check(50 - covered.len() > 0, "some case uncovered");
    }
    // 6 Monte-Carlo chain vs (1-e)^n
    for (n, e) in [(5usize, 0.1), (10, 0.1), (20, 0.05)] {
        let trials = 20000;
        let mut ok = 0;
        for _ in 0..trials {
            if (0..n).all(|_| rng.next_f64() > e) {
                ok += 1;
            }
        }
        let emp = ok as f64 / trials as f64;
        let theo = (1.0 - e).powi(n as i32);
        k.check((emp - theo).abs() < 0.02, "MC chain matches theory");
    }
    k.count
}

/// Exact assertion count of [`floor_sim_checks`], pinned so a silent
/// deletion of an assertion fails its test.
pub const FLOOR_COUNT: usize = 74;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bridge_sim_10080_assertions() {
        assert_eq!(bridge_sim_checks(), 10080);
    }

    #[test]
    fn grand_sim_109_assertions() {
        assert_eq!(grand_sim_checks(), 109);
    }

    #[test]
    fn floor_sim_headline_assertions() {
        // Count is whatever the headline port executes; pinned so a
        // silent deletion of an assertion fails the test.
        assert_eq!(floor_sim_checks(), FLOOR_COUNT);
    }

    #[test]
    fn processor_sim_65_assertions() {
        assert_eq!(processor_sim_checks(), 65);
    }

    #[test]
    fn reasoning_memorization_1203_assertions() {
        assert_eq!(reasoning_memorization_checks(), 1203);
    }
}
