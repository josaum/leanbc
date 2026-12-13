use lbc_isa::{Arena, ConstantInfo, ExprId, ExprKind};
use std::collections::HashSet;
use std::time::Instant;

/// Dimension of View A (persistent `PermArena` statement / `.lbc v1` + Holland-Schema descriptor).
pub const FEAT_DIM_A: usize = 24;
/// Dimension of View B (pre-apoptosis `ScratchArena` proof/body `.lbc3` Cayley-Napier-Dirac descriptor).
pub const FEAT_DIM_B: usize = 24;

/// A paired multi-view declaration observation captured right before apoptosis wipes `ScratchArena`:
/// - `view_a`: canonical statement / interface bytecode representation (survives in `PermArena`)
/// - `view_b`: proof / body `.lbc3`-style structural & dynamic representation (pruned by apoptosis)
#[derive(Clone, Debug)]
pub struct BytecodePair {
    #[allow(dead_code)]
    pub name: String,
    #[allow(dead_code)]
    pub decl_kind: u8,
    pub view_a: [f64; FEAT_DIM_A],
    pub view_b: [f64; FEAT_DIM_B],
}

#[inline]
fn log1p_u(v: usize) -> f64 {
    ((v as f64) + 1.0).ln()
}

/// Extracts View A (interface / statement bytecode descriptor) + View B (pre-apoptosis body / proof
/// bytecode descriptor) directly from live `lbc-isa::Arena` right before `ScratchArena` apoptosis.
/// Returns `None` for declarations with no separate body (e.g., axioms) unless they have a body.
pub fn extract_decl_bytecode_pair(
    arena: &Arena,
    decl: &ConstantInfo,
    vm_steps: u64,
    whnf_calls: u64,
) -> Option<BytecodePair> {
    let (decl_kind, body_root) = match decl {
        ConstantInfo::Def(v) => (1u8, Some(v.value)),
        ConstantInfo::Thm(v) => (2u8, Some(v.value)),
        ConstantInfo::Opaque(v) => (3u8, Some(v.value)),
        _ => return None,
    };
    let body_id = body_root?;
    let ty_id = decl.header().ty;
    let name = arena.format_name(decl.header().name);

    let mut view_a = [0.0f64; FEAT_DIM_A];
    let mut view_b = [0.0f64; FEAT_DIM_B];

    // --- VIEW A: Statement / Type Bytecode Descriptor (PermArena `.lbc v1` + Holland profile) ---
    {
        let mut seen: HashSet<u32> = HashSet::new();
        let mut stack: Vec<(ExprId, u32)> = vec![(ty_id, 0)];
        let mut tag_cnt = [0usize; 12];
        let mut max_depth = 0u32;
        let mut const_set: HashSet<u32> = HashSet::new();
        let mut max_bvar = 0u32;
        let mut delta_buckets = [0usize; 4];

        while let Some((e, depth)) = stack.pop() {
            if !seen.insert(e.0) || seen.len() > 4096 {
                continue;
            }
            if depth > max_depth {
                max_depth = depth;
            }
            let e_idx = e.raw_index() as u32;
            match arena.expr_kind(e) {
                ExprKind::BVar(i) => {
                    tag_cnt[0] += 1;
                    if i + 1 > max_bvar {
                        max_bvar = i + 1;
                    }
                }
                ExprKind::FVar(_) => tag_cnt[1] += 1,
                ExprKind::Sort(_) => tag_cnt[2] += 1,
                ExprKind::Const { id, .. } => {
                    tag_cnt[3] += 1;
                    const_set.insert(id.0);
                }
                ExprKind::App { fn_expr, arg } => {
                    tag_cnt[4] += 1;
                    for c in [fn_expr, arg] {
                        let d = e_idx.abs_diff(c.raw_index() as u32);
                        let b = if d <= 1 {
                            0
                        } else if d <= 8 {
                            1
                        } else if d <= 64 {
                            2
                        } else {
                            3
                        };
                        delta_buckets[b] += 1;
                        stack.push((c, depth + 1));
                    }
                }
                ExprKind::Lam {
                    binder_type, body, ..
                } => {
                    tag_cnt[5] += 1;
                    stack.push((binder_type, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    tag_cnt[6] += 1;
                    stack.push((binder_type, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Let { ty, val, body, .. } => {
                    tag_cnt[7] += 1;
                    stack.push((ty, depth + 1));
                    stack.push((val, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Proj {
                    type_id,
                    struct_expr,
                    ..
                } => {
                    tag_cnt[8] += 1;
                    const_set.insert(type_id.0);
                    stack.push((struct_expr, depth + 1));
                }
                ExprKind::LitNatSmall(_) => tag_cnt[9] += 1,
                ExprKind::LitStr(_) => tag_cnt[10] += 1,
                ExprKind::LitNatBig(_) => tag_cnt[11] += 1,
            }
        }

        // Count leading Pi binders (statement telescope length).
        let mut pi_len = 0usize;
        let mut cur = ty_id;
        while let ExprKind::Pi { body, .. } = arena.expr_kind(cur) {
            pi_len += 1;
            cur = body;
            if pi_len >= 128 {
                break;
            }
        }

        let total = seen.len().max(1) as f64;
        // [0..12]: normalized core tag distribution + log-scale magnitude
        for t in 0..12 {
            view_a[t] = (tag_cnt[t] as f64) / total;
        }
        view_a[12] = log1p_u(seen.len());
        view_a[13] = log1p_u(max_depth as usize);
        view_a[14] = log1p_u(pi_len);
        view_a[15] = log1p_u(decl.header().level_params.len());
        view_a[16] = log1p_u(const_set.len());
        view_a[17] = log1p_u(max_bvar as usize);
        view_a[18] = if decl_kind == 2 { 1.0 } else { 0.0 }; // theorem vs def
        view_a[19] = (tag_cnt[4] as f64) / (tag_cnt[3].max(1) as f64).ln_1p().max(1.0);
        let d_sum = delta_buckets.iter().sum::<usize>().max(1) as f64;
        for b in 0..4 {
            view_a[20 + b] = (delta_buckets[b] as f64) / d_sum;
        }
    }

    // --- VIEW B: Pre-Apoptosis Proof / Body `.lbc3` Cayley-Napier-Dirac-Maxwell Descriptor ---
    {
        let mut seen: HashSet<u32> = HashSet::new();
        let mut stack: Vec<(ExprId, u32)> = vec![(body_id, 0)];
        let mut max_depth = 0u32;
        let mut app_spine2 = 0usize;
        let mut app_spine4 = 0usize;
        let mut lam2 = 0usize;
        let mut pi2 = 0usize;
        let mut app_right_app = 0usize;
        let mut proj_cnt = 0usize;
        let mut let_cnt = 0usize;
        let mut bvar_cnt = 0usize;
        let mut const_cnt = 0usize;
        let mut lit_cnt = 0usize;
        let mut scratch_cnt = 0usize;
        let mut const_ring = [u32::MAX; 32];
        let mut const_ring_len = 0usize;
        let mut const_mtf_hits = 0usize;
        let mut napier_hist = [0usize; 6]; // exp buckets: 0(d<=1), 1(d<=3), 2(d<=15), 3(d<=63), 4(d<=511), 5(512+)

        while let Some((e, depth)) = stack.pop() {
            if !seen.insert(e.0) || seen.len() > 8192 {
                continue;
            }
            if e.is_scratch() {
                scratch_cnt += 1;
            }
            if depth > max_depth {
                max_depth = depth;
            }
            let e_idx = e.raw_index() as u32;
            match arena.expr_kind(e) {
                ExprKind::BVar(_) => bvar_cnt += 1,
                ExprKind::Const { id, .. } => {
                    const_cnt += 1;
                    // Track Dirac 32-slot MTF hit rate on proof-body constants.
                    let mut hit = None;
                    for i in 0..const_ring_len {
                        if const_ring[i] == id.0 {
                            hit = Some(i);
                            break;
                        }
                    }
                    if let Some(pos) = hit {
                        const_mtf_hits += 1;
                        if pos > 0 {
                            const_ring.copy_within(0..pos, 1);
                            const_ring[0] = id.0;
                        }
                    } else {
                        let cpy = if const_ring_len < 32 {
                            let p = const_ring_len;
                            const_ring_len += 1;
                            p
                        } else {
                            31
                        };
                        if cpy > 0 {
                            const_ring.copy_within(0..cpy, 1);
                        }
                        const_ring[0] = id.0;
                    }
                }
                ExprKind::App { fn_expr, arg } => {
                    if matches!(arena.expr_kind(fn_expr), ExprKind::App { .. }) {
                        app_spine2 += 1;
                        if let ExprKind::App { fn_expr: f2, .. } = arena.expr_kind(fn_expr) {
                            if let ExprKind::App { fn_expr: f3, .. } = arena.expr_kind(f2) {
                                if matches!(arena.expr_kind(f3), ExprKind::App { .. }) {
                                    app_spine4 += 1;
                                }
                            }
                        }
                    }
                    if matches!(arena.expr_kind(arg), ExprKind::App { .. }) {
                        app_right_app += 1;
                    }
                    for c in [fn_expr, arg] {
                        let d = e_idx.abs_diff(c.raw_index() as u32);
                        let b = if d <= 1 {
                            0
                        } else if d <= 3 {
                            1
                        } else if d <= 15 {
                            2
                        } else if d <= 63 {
                            3
                        } else if d <= 511 {
                            4
                        } else {
                            5
                        };
                        napier_hist[b] += 1;
                        stack.push((c, depth + 1));
                    }
                }
                ExprKind::Lam {
                    binder_type, body, ..
                } => {
                    if matches!(arena.expr_kind(body), ExprKind::Lam { .. }) {
                        lam2 += 1;
                    }
                    stack.push((binder_type, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    if matches!(arena.expr_kind(body), ExprKind::Pi { .. }) {
                        pi2 += 1;
                    }
                    stack.push((binder_type, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Let { ty, val, body, .. } => {
                    let_cnt += 1;
                    stack.push((ty, depth + 1));
                    stack.push((val, depth + 1));
                    stack.push((body, depth + 1));
                }
                ExprKind::Proj { struct_expr, .. } => {
                    proj_cnt += 1;
                    stack.push((struct_expr, depth + 1));
                }
                ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) | ExprKind::LitStr(_) => {
                    lit_cnt += 1;
                }
                ExprKind::FVar(_) | ExprKind::Sort(_) => {}
            }
        }

        // Count leading Lam binders (proof/def arity).
        let mut lam_len = 0usize;
        let mut cur = body_id;
        while let ExprKind::Lam { body, .. } = arena.expr_kind(cur) {
            lam_len += 1;
            cur = body;
            if lam_len >= 128 {
                break;
            }
        }

        let total = seen.len().max(1) as f64;
        let n_sum = napier_hist.iter().sum::<usize>().max(1) as f64;

        // [0..5]: Cayley DAG Re-Pair structural motif densities
        view_b[0] = (app_spine2 as f64) / total;
        view_b[1] = (app_spine4 as f64) / total;
        view_b[2] = (lam2 as f64) / total;
        view_b[3] = (pi2 as f64) / total;
        view_b[4] = (app_right_app as f64) / total;
        // [5..11]: Napier log-scale edge-delta distribution
        for b in 0..6 {
            view_b[5 + b] = (napier_hist[b] as f64) / n_sum;
        }
        // [11..18]: Dirac MTF + core proof-term structural densities
        view_b[11] = (const_mtf_hits as f64) / (const_cnt.max(1) as f64);
        view_b[12] = (bvar_cnt as f64) / total;
        view_b[13] = (const_cnt as f64) / total;
        view_b[14] = (proj_cnt as f64) / total;
        view_b[15] = (let_cnt as f64) / total;
        view_b[16] = (lit_cnt as f64) / total;
        view_b[17] = (scratch_cnt as f64) / total;
        // [18..24]: Scale & kernel VM dynamics
        view_b[18] = log1p_u(seen.len());
        view_b[19] = log1p_u(max_depth as usize);
        view_b[20] = log1p_u(lam_len);
        view_b[21] = ((vm_steps as f64) + 1.0).ln();
        view_b[22] = ((whnf_calls as f64) + 1.0).ln();
        view_b[23] = log1p_u(const_ring_len);
    }

    Some(BytecodePair {
        name,
        decl_kind,
        view_a,
        view_b,
    })
}

// ============================================================================
// Deterministic Zero-Dependency PRNG (SplitMix64 + Box-Muller for S^{d-1} sketches)
// ============================================================================

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_f64(&mut self) -> f64 {
        // Strictly in (0, 1) for safe Box-Muller `ln`.
        let u = (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64));
        u.clamp(1e-15, 1.0 - 1e-15)
    }

    #[inline]
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64();
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }

    /// Samples `m` unit directions uniformly on `S^{d-1}` (row-major `m x d`).
    fn sample_unit_sketches(&mut self, m: usize, d: usize) -> Vec<f64> {
        let mut u = vec![0.0f64; m * d];
        for row in 0..m {
            let mut norm2 = 0.0;
            for j in 0..d {
                let g = self.next_normal();
                u[row * d + j] = g;
                norm2 += g * g;
            }
            let inv = 1.0 / norm2.sqrt().max(1e-12);
            for j in 0..d {
                u[row * d + j] *= inv;
            }
        }
        u
    }
}

// ============================================================================
// Exact Epps-Pulley SIGReg (Sketched Isotropic Gaussian Regularization — LeJEPA)
// ============================================================================

/// Quadrature grid on `t ∈ (0, 4.5]` using exact Epps-Pulley Gaussian weight `exp(-t^2 / 2)`.
/// By even/odd symmetry of `cos(t s)` and `sin(t s)` and `t=0` contributing `0`, integrating
/// over `[-T, T]` equals `2 * ∫_0^T w(t) |φ_hat(t) - φ_N(t)|^2 dt`.
const EP_NODES: usize = 16;

struct EppsPulleyGrid {
    t: [f64; EP_NODES],
    /// Combined quadrature weight `2 * dt * exp(-t_q^2 / 2)` (trapezoidal / midpoint).
    w: [f64; EP_NODES],
    /// Target standard normal characteristic function `phi_target[q] = exp(-t_q^2 / 2)`.
    phi: [f64; EP_NODES],
}

impl EppsPulleyGrid {
    fn new() -> Self {
        let t_max = 4.5f64;
        let dt = t_max / (EP_NODES as f64);
        let mut t = [0.0; EP_NODES];
        let mut w = [0.0; EP_NODES];
        let mut phi = [0.0; EP_NODES];
        for q in 0..EP_NODES {
            let tq = ((q as f64) + 0.5) * dt;
            let e = (-0.5 * tq * tq).exp();
            t[q] = tq;
            phi[q] = e;
            w[q] = 2.0 * dt * e;
        }
        Self { t, w, phi }
    }
}

/// Computes exact **SIGReg (Sketched Isotropic Gaussian Regularization)** loss and its
/// closed-form analytic gradient `dL / dZ` for a batch `Z` (`n x d`, row-major) along
/// `m` unit sketch directions `U` (`m x d`, row-major).
///
/// Mathematical definition (Balestriero & LeCun, LeJEPA):
/// `L_SIGReg(Z) = (1 / M) Σ_m Σ_q w_q [ (mean_i cos(t_q s_{i,m}) - exp(-t_q^2 / 2))^2 + (mean_i sin(t_q s_{i,m}))^2 ]`
/// where `s_{i,m} = u_m^T z_i`.
pub fn sigreg_loss_and_grad(
    z: &[f64],
    n: usize,
    d: usize,
    sketches: &[f64],
    m: usize,
    grad_z: &mut [f64],
) -> f64 {
    let grid = EppsPulleyGrid::new();
    let inv_n = 1.0 / (n as f64);
    let inv_m = 1.0 / (m as f64);
    let mut total_loss = 0.0f64;
    let mut proj = vec![0.0f64; n];
    let mut grad_s = vec![0.0f64; n];

    for sk in 0..m {
        let u = &sketches[sk * d..(sk + 1) * d];
        for i in 0..n {
            let zi = &z[i * d..(i + 1) * d];
            let mut s = 0.0;
            for j in 0..d {
                s += zi[j] * u[j];
            }
            proj[i] = s;
            grad_s[i] = 0.0;
        }

        let mut sk_loss = 0.0;
        for q in 0..EP_NODES {
            let tq = grid.t[q];
            let wq = grid.w[q];
            let target = grid.phi[q];

            let mut mean_c = 0.0;
            let mut mean_s = 0.0;
            for &si in &proj {
                let (sn, cs) = (tq * si).sin_cos();
                mean_c += cs;
                mean_s += sn;
            }
            mean_c *= inv_n;
            mean_s *= inv_n;

            let dc = mean_c - target;
            let ds = mean_s;
            sk_loss += wq * (dc * dc + ds * ds);

            let scale = 2.0 * inv_m * inv_n * wq * tq;
            for i in 0..n {
                let (sn, cs) = (tq * proj[i]).sin_cos();
                grad_s[i] += scale * (-dc * sn + ds * cs);
            }
        }
        total_loss += sk_loss * inv_m;

        // Backpropagate `dL / dz_i += grad_s[i] * u_m`.
        for i in 0..n {
            let gs = grad_s[i];
            let gz = &mut grad_z[i * d..(i + 1) * d];
            for j in 0..d {
                gz[j] += gs * u[j];
            }
        }
    }

    total_loss
}

// ============================================================================
// Linear Bytecode Latent Projector trained with LeJEPA + SIGReg (Adam)
// ============================================================================

#[derive(Clone, Debug)]
pub struct LinearBytecodeProjector {
    #[allow(dead_code)]
    pub dim_a: usize,
    #[allow(dead_code)]
    pub dim_b: usize,
    pub latent_dim: usize,
    /// `W_A`: `latent_dim x dim_a`
    pub w_a: Vec<f64>,
    pub b_a: Vec<f64>,
    /// `W_B`: `latent_dim x dim_b`
    pub w_b: Vec<f64>,
    pub b_b: Vec<f64>,
    /// Linear cross-bytecode projection `P`: `latent_dim x latent_dim` mapping `z_A -> z_B`.
    pub proj_p: Vec<f64>,
}

impl LinearBytecodeProjector {
    fn init(dim_a: usize, dim_b: usize, latent_dim: usize, rng: &mut Rng) -> Self {
        let sa = (1.0 / (dim_a as f64)).sqrt();
        let sb = (1.0 / (dim_b as f64)).sqrt();
        let mut w_a = vec![0.0; latent_dim * dim_a];
        let mut w_b = vec![0.0; latent_dim * dim_b];
        for v in &mut w_a {
            *v = rng.next_normal() * sa;
        }
        for v in &mut w_b {
            *v = rng.next_normal() * sb;
        }
        // Initialize linear predictor `P` close to identity `I_d`.
        let mut proj_p = vec![0.0; latent_dim * latent_dim];
        for i in 0..latent_dim {
            proj_p[i * latent_dim + i] = 1.0;
        }
        Self {
            dim_a,
            dim_b,
            latent_dim,
            w_a,
            b_a: vec![0.0; latent_dim],
            w_b,
            b_b: vec![0.0; latent_dim],
            proj_p,
        }
    }

    fn encode_batch(w: &[f64], b: &[f64], x: &[f64], n: usize, din: usize, dout: usize) -> Vec<f64> {
        let mut z = vec![0.0; n * dout];
        for i in 0..n {
            let xi = &x[i * din..(i + 1) * din];
            let zi = &mut z[i * dout..(i + 1) * dout];
            for o in 0..dout {
                let wrow = &w[o * din..(o + 1) * din];
                let mut acc = b[o];
                for j in 0..din {
                    acc += wrow[j] * xi[j];
                }
                zi[o] = acc;
            }
        }
        z
    }

    pub fn project_a_to_b(&self, z_a: &[f64], n: usize) -> Vec<f64> {
        let d = self.latent_dim;
        let mut out = vec![0.0; n * d];
        for i in 0..n {
            let za = &z_a[i * d..(i + 1) * d];
            let oi = &mut out[i * d..(i + 1) * d];
            for r in 0..d {
                let prow = &self.proj_p[r * d..(r + 1) * d];
                let mut acc = 0.0;
                for c in 0..d {
                    acc += prow[c] * za[c];
                }
                oi[r] = acc;
            }
        }
        out
    }
}

struct AdamState {
    m: Vec<f64>,
    v: Vec<f64>,
    step: u32,
}

impl AdamState {
    fn new(len: usize) -> Self {
        Self {
            m: vec![0.0; len],
            v: vec![0.0; len],
            step: 0,
        }
    }

    fn update(&mut self, params: &mut [f64], grads: &[f64], lr: f64, weight_decay: f64) {
        self.step += 1;
        let b1 = 0.9f64;
        let b2 = 0.999f64;
        let eps = 1e-8;
        let bc1 = 1.0 - b1.powi(self.step as i32);
        let bc2 = 1.0 - b2.powi(self.step as i32);
        for i in 0..params.len() {
            let g = grads[i] + weight_decay * params[i];
            self.m[i] = b1 * self.m[i] + (1.0 - b1) * g;
            self.v[i] = b2 * self.v[i] + (1.0 - b2) * g * g;
            let m_hat = self.m[i] / bc1;
            let v_hat = self.v[i] / bc2;
            params[i] -= lr * m_hat / (v_hat.sqrt() + eps);
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub struct IsotropyMetrics {
    pub epps_pulley_sigreg: f64,
    pub mean_l2_norm: f64,
    pub cov_frob_err_norm: f64,
    pub effective_rank: f64,
    pub min_var: f64,
    pub max_var: f64,
}

#[derive(Clone, Debug)]
pub struct LejepaEvalMetrics {
    pub label: &'static str,
    #[allow(dead_code)]
    pub lambda: f64,
    #[allow(dead_code)]
    pub train_pred_mse: f64,
    pub test_pred_mse: f64,
    pub iso_a: IsotropyMetrics,
    pub iso_b: IsotropyMetrics,
    pub recall_at_1: f64,
    pub recall_at_5: f64,
    pub recall_at_10: f64,
    pub mrr: f64,
    pub clean_residual: f64,
    pub anomaly_residual: f64,
    pub anomaly_auroc: f64,
    pub train_ms: f64,
}

/// Computes exact Isotropic Gaussian `N(0, I_d)` diagnostics on a held-out latent matrix `Z` (`n x d`).
pub fn measure_isotropy(z: &[f64], n: usize, d: usize, seed: u64) -> IsotropyMetrics {
    let mut rng = Rng::new(seed);
    let sketches = rng.sample_unit_sketches(128, d);
    let mut dummy_grad = vec![0.0; n * d];
    let ep = sigreg_loss_and_grad(z, n, d, &sketches, 128, &mut dummy_grad);

    let inv_n = 1.0 / (n as f64);
    let mut mean = vec![0.0; d];
    for i in 0..n {
        for j in 0..d {
            mean[j] += z[i * d + j];
        }
    }
    for j in 0..d {
        mean[j] *= inv_n;
    }
    let mean_l2_norm = mean.iter().map(|v| v * v).sum::<f64>().sqrt();

    let mut cov = vec![0.0; d * d];
    for i in 0..n {
        let zi = &z[i * d..(i + 1) * d];
        for r in 0..d {
            let dr = zi[r] - mean[r];
            for c in 0..d {
                cov[r * d + c] += dr * (zi[c] - mean[c]);
            }
        }
    }
    for v in &mut cov {
        *v *= inv_n;
    }

    let mut frob2 = 0.0;
    let mut min_var = f64::INFINITY;
    let mut max_var = 0.0f64;
    for r in 0..d {
        let diag = cov[r * d + r];
        if diag < min_var {
            min_var = diag;
        }
        if diag > max_var {
            max_var = diag;
        }
        for c in 0..d {
            let target = if r == c { 1.0 } else { 0.0 };
            let diff = cov[r * d + c] - target;
            frob2 += diff * diff;
        }
    }
    let cov_frob_err_norm = (frob2 / (d as f64)).sqrt();

    // Compute exact eigenvalues of symmetric `d x d` covariance via cyclic Jacobi rotations
    // to measure exact spectral effective rank `exp(-sum p_i ln p_i)` (target == `d`).
    let mut a = cov;
    for _sweep in 0..24 {
        for p in 0..d {
            for q in (p + 1)..d {
                let apq = a[p * d + q];
                if apq.abs() < 1e-12 {
                    continue;
                }
                let app = a[p * d + p];
                let aqq = a[q * d + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * d + p] = app - t * apq;
                a[q * d + q] = aqq + t * apq;
                a[p * d + q] = 0.0;
                a[q * d + p] = 0.0;
                for k in 0..d {
                    if k != p && k != q {
                        let akp = a[k * d + p];
                        let akq = a[k * d + q];
                        let nkp = c * akp - s * akq;
                        let nkq = s * akp + c * akq;
                        a[k * d + p] = nkp;
                        a[p * d + k] = nkp;
                        a[k * d + q] = nkq;
                        a[q * d + k] = nkq;
                    }
                }
            }
        }
    }
    let mut tr = 0.0;
    let mut eigs = Vec::with_capacity(d);
    for i in 0..d {
        let ev = a[i * d + i].max(0.0);
        eigs.push(ev);
        tr += ev;
    }
    let effective_rank = if tr <= 1e-12 {
        0.0
    } else {
        let mut h = 0.0;
        for ev in eigs {
            let p = ev / tr;
            if p > 1e-15 {
                h -= p * p.ln();
            }
        }
        h.exp()
    };

    IsotropyMetrics {
        epps_pulley_sigreg: ep,
        mean_l2_norm,
        cov_frob_err_norm,
        effective_rank,
        min_var,
        max_var,
    }
}

/// Trains a `LinearBytecodeProjector` under `(1 - λ) L_pred(P z_A, z_B) + (λ/2)(SIGReg(z_A) + SIGReg(z_B))`
/// and evaluates it strictly out-of-sample on held-out declarations.
#[allow(clippy::too_many_arguments)]
fn train_and_eval_regime(
    label: &'static str,
    x_a_tr: &[f64],
    x_b_tr: &[f64],
    n_tr: usize,
    x_a_te: &[f64],
    x_b_te: &[f64],
    n_te: usize,
    latent_dim: usize,
    lambda: f64,
    epochs: usize,
    sketches_per_step: usize,
    seed: u64,
) -> (LinearBytecodeProjector, LejepaEvalMetrics) {
    let t0 = Instant::now();
    let mut rng = Rng::new(seed);
    let mut model = LinearBytecodeProjector::init(FEAT_DIM_A, FEAT_DIM_B, latent_dim, &mut rng);

    let mut opt_wa = AdamState::new(model.w_a.len());
    let mut opt_ba = AdamState::new(model.b_a.len());
    let mut opt_wb = AdamState::new(model.w_b.len());
    let mut opt_bb = AdamState::new(model.b_b.len());
    let mut opt_p = AdamState::new(model.proj_p.len());

    let batch_size = n_tr.min(512);
    let steps_per_epoch = (n_tr + batch_size - 1) / batch_size;
    let mut perm: Vec<usize> = (0..n_tr).collect();
    let d = latent_dim;

    let mut bx_a = vec![0.0; batch_size * FEAT_DIM_A];
    let mut bx_b = vec![0.0; batch_size * FEAT_DIM_B];

    for ep in 0..epochs {
        // Fisher-Yates shuffle
        for i in (1..n_tr).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            perm.swap(i, j);
        }
        // Cosine learning rate decay
        let prog = (ep as f64) / (epochs.max(1) as f64);
        let lr = 0.025 * (0.1 + 0.9 * 0.5 * (1.0 + (std::f64::consts::PI * prog).cos()));

        for step in 0..steps_per_epoch {
            let start = step * batch_size;
            let end = (start + batch_size).min(n_tr);
            let bs = end - start;
            if bs < 8 {
                continue;
            }
            for (bi, &idx) in perm[start..end].iter().enumerate() {
                bx_a[bi * FEAT_DIM_A..(bi + 1) * FEAT_DIM_A]
                    .copy_from_slice(&x_a_tr[idx * FEAT_DIM_A..(idx + 1) * FEAT_DIM_A]);
                bx_b[bi * FEAT_DIM_B..(bi + 1) * FEAT_DIM_B]
                    .copy_from_slice(&x_b_tr[idx * FEAT_DIM_B..(idx + 1) * FEAT_DIM_B]);
            }

            let z_a = LinearBytecodeProjector::encode_batch(
                &model.w_a,
                &model.b_a,
                &bx_a[..bs * FEAT_DIM_A],
                bs,
                FEAT_DIM_A,
                d,
            );
            let z_b = LinearBytecodeProjector::encode_batch(
                &model.w_b,
                &model.b_b,
                &bx_b[..bs * FEAT_DIM_B],
                bs,
                FEAT_DIM_B,
                d,
            );
            let z_hat = model.project_a_to_b(&z_a, bs);

            // Gradient of `(1 - λ) * (1 / (bs * d)) * Σ ||P z_A - z_B||^2`
            let mut gz_a = vec![0.0; bs * d];
            let mut gz_b = vec![0.0; bs * d];
            let mut gp = vec![0.0; d * d];

            let pred_scale = 2.0 * (1.0 - lambda) / ((bs * d) as f64);
            for i in 0..bs {
                let za = &z_a[i * d..(i + 1) * d];
                let zb = &z_b[i * d..(i + 1) * d];
                let zh = &z_hat[i * d..(i + 1) * d];
                let gza = &mut gz_a[i * d..(i + 1) * d];
                let gzb = &mut gz_b[i * d..(i + 1) * d];
                for r in 0..d {
                    let diff = (zh[r] - zb[r]) * pred_scale;
                    gzb[r] -= diff;
                    let prow = &model.proj_p[r * d..(r + 1) * d];
                    let gprow = &mut gp[r * d..(r + 1) * d];
                    for c in 0..d {
                        gprow[c] += diff * za[c];
                        gza[c] += diff * prow[c];
                    }
                }
            }

            // Add exact Epps-Pulley SIGReg gradients on BOTH `z_A` and `z_B`!
            if lambda > 0.0 {
                let sk_a = rng.sample_unit_sketches(sketches_per_step, d);
                let sk_b = rng.sample_unit_sketches(sketches_per_step, d);
                let mut sg_a = vec![0.0; bs * d];
                let mut sg_b = vec![0.0; bs * d];
                let _ = sigreg_loss_and_grad(&z_a, bs, d, &sk_a, sketches_per_step, &mut sg_a);
                let _ = sigreg_loss_and_grad(&z_b, bs, d, &sk_b, sketches_per_step, &mut sg_b);
                let w_reg = 0.5 * lambda;
                for i in 0..(bs * d) {
                    gz_a[i] += w_reg * sg_a[i];
                    gz_b[i] += w_reg * sg_b[i];
                }
            }

            // Backprop into `(W_A, b_A)` and `(W_B, b_B)`.
            let mut gwa = vec![0.0; d * FEAT_DIM_A];
            let mut gba = vec![0.0; d];
            let mut gwb = vec![0.0; d * FEAT_DIM_B];
            let mut gbb = vec![0.0; d];
            for i in 0..bs {
                let xa = &bx_a[i * FEAT_DIM_A..(i + 1) * FEAT_DIM_A];
                let xb = &bx_b[i * FEAT_DIM_B..(i + 1) * FEAT_DIM_B];
                let gza = &gz_a[i * d..(i + 1) * d];
                let gzb = &gz_b[i * d..(i + 1) * d];
                for o in 0..d {
                    let ga = gza[o];
                    let gb = gzb[o];
                    gba[o] += ga;
                    gbb[o] += gb;
                    let wra = &mut gwa[o * FEAT_DIM_A..(o + 1) * FEAT_DIM_A];
                    for j in 0..FEAT_DIM_A {
                        wra[j] += ga * xa[j];
                    }
                    let wrb = &mut gwb[o * FEAT_DIM_B..(o + 1) * FEAT_DIM_B];
                    for j in 0..FEAT_DIM_B {
                        wrb[j] += gb * xb[j];
                    }
                }
            }

            opt_wa.update(&mut model.w_a, &gwa, lr, 1e-4);
            opt_ba.update(&mut model.b_a, &gba, lr, 0.0);
            opt_wb.update(&mut model.w_b, &gwb, lr, 1e-4);
            opt_bb.update(&mut model.b_b, &gbb, lr, 0.0);
            opt_p.update(&mut model.proj_p, &gp, lr, 1e-4);
        }
    }
    let train_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // Evaluate strictly out-of-sample on held-out test set!
    let z_a_tr =
        LinearBytecodeProjector::encode_batch(&model.w_a, &model.b_a, x_a_tr, n_tr, FEAT_DIM_A, d);
    let z_b_tr =
        LinearBytecodeProjector::encode_batch(&model.w_b, &model.b_b, x_b_tr, n_tr, FEAT_DIM_B, d);
    let z_hat_tr = model.project_a_to_b(&z_a_tr, n_tr);
    let train_pred_mse = z_hat_tr
        .iter()
        .zip(z_b_tr.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum::<f64>()
        / ((n_tr * d) as f64);

    let z_a_te =
        LinearBytecodeProjector::encode_batch(&model.w_a, &model.b_a, x_a_te, n_te, FEAT_DIM_A, d);
    let z_b_te =
        LinearBytecodeProjector::encode_batch(&model.w_b, &model.b_b, x_b_te, n_te, FEAT_DIM_B, d);
    let z_hat_te = model.project_a_to_b(&z_a_te, n_te);
    let test_pred_mse = z_hat_te
        .iter()
        .zip(z_b_te.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum::<f64>()
        / ((n_te * d) as f64);

    let iso_a = measure_isotropy(&z_a_te, n_te, d, seed ^ 0xA11CE);
    let iso_b = measure_isotropy(&z_b_te, n_te, d, seed ^ 0xB0B0B);

    // Cross-bytecode retrieval (`z_hat = P z_A` querying held-out `z_B` pool of size `min(n_te, 500)`).
    let pool_n = n_te.min(500);
    let mut r1 = 0usize;
    let mut r5 = 0usize;
    let mut r10 = 0usize;
    let mut mrr_sum = 0.0f64;
    let mut clean_res = Vec::with_capacity(pool_n);
    let mut anom_res = Vec::with_capacity(pool_n);

    for i in 0..pool_n {
        let q = &z_hat_te[i * d..(i + 1) * d];
        let mut self_dist = 0.0;
        for k in 0..d {
            let diff = q[k] - z_b_te[i * d + k];
            self_dist += diff * diff;
        }
        clean_res.push(self_dist);
        // Mismatched / corrupted proof pair `(i, (i + 137) % pool_n)`:
        let j_bad = (i + 137) % pool_n;
        let mut bad_dist = 0.0;
        for k in 0..d {
            let diff = q[k] - z_b_te[j_bad * d + k];
            bad_dist += diff * diff;
        }
        anom_res.push(bad_dist);

        let mut rank = 1usize;
        for j in 0..pool_n {
            if j == i {
                continue;
            }
            let mut dist = 0.0;
            let cand = &z_b_te[j * d..(j + 1) * d];
            for k in 0..d {
                let diff = q[k] - cand[k];
                dist += diff * diff;
            }
            if dist < self_dist || (dist == self_dist && j < i) {
                rank += 1;
            }
        }
        if rank == 1 {
            r1 += 1;
        }
        if rank <= 5 {
            r5 += 1;
        }
        if rank <= 10 {
            r10 += 1;
        }
        mrr_sum += 1.0 / (rank as f64);
    }

    // Exact Mann-Whitney AUROC for clean vs mismatched proof anomaly detection.
    let mut wins = 0.0f64;
    for &c in &clean_res {
        for &a in &anom_res {
            if a > c {
                wins += 1.0;
            } else if a == c {
                wins += 0.5;
            }
        }
    }
    let anomaly_auroc = wins / ((pool_n * pool_n).max(1) as f64);
    let clean_residual = clean_res.iter().sum::<f64>() / (pool_n.max(1) as f64);
    let anomaly_residual = anom_res.iter().sum::<f64>() / (pool_n.max(1) as f64);

    let metrics = LejepaEvalMetrics {
        label,
        lambda,
        train_pred_mse,
        test_pred_mse,
        iso_a,
        iso_b,
        recall_at_1: 100.0 * (r1 as f64) / (pool_n.max(1) as f64),
        recall_at_5: 100.0 * (r5 as f64) / (pool_n.max(1) as f64),
        recall_at_10: 100.0 * (r10 as f64) / (pool_n.max(1) as f64),
        mrr: mrr_sum / (pool_n.max(1) as f64),
        clean_residual,
        anomaly_residual,
        anomaly_auroc,
        train_ms,
    };
    (model, metrics)
}

#[derive(Clone, Debug)]
pub struct LejepaAblationReport {
    pub total_pairs: usize,
    pub train_pairs: usize,
    pub test_pairs: usize,
    pub latent_dim: usize,
    pub unregularized: LejepaEvalMetrics,
    pub sigreg_mild: LejepaEvalMetrics,
    pub sigreg_strong: LejepaEvalMetrics,
}

/// Runs a full, honest 80/20 out-of-sample LeJEPA + SIGReg ablation comparing:
/// 1. Unregularized JEPA (`λ = 0.0` — exposes dimensional collapse)
/// 2. SIGReg-Regularized LeJEPA (`λ = 0.35` — balanced prediction + isotropic Gaussian)
/// 3. Strong SIGReg LeJEPA (`λ = 0.70` — tight `N(0, I_d)` geometry)
pub fn run_lejepa_ablation(
    pairs: &[BytecodePair],
    latent_dim: usize,
    epochs: usize,
) -> Result<LejepaAblationReport, String> {
    if pairs.len() < 40 {
        return Err(format!(
            "need at least 40 declarations with bodies for LeJEPA split; got {}",
            pairs.len()
        ));
    }
    let mut rng = Rng::new(0x1E7E_BA5E_CAFE_BABEu64);
    let mut order: Vec<usize> = (0..pairs.len()).collect();
    for i in (1..order.len()).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        order.swap(i, j);
    }
    let n_tr = (pairs.len() * 4) / 5;
    let n_te = pairs.len() - n_tr;

    // Fit per-feature standardization strictly on the training split (zero test leakage!).
    let mut mean_a = [0.0f64; FEAT_DIM_A];
    let mut std_a = [0.0f64; FEAT_DIM_A];
    let mut mean_b = [0.0f64; FEAT_DIM_B];
    let mut std_b = [0.0f64; FEAT_DIM_B];
    for &idx in &order[..n_tr] {
        for j in 0..FEAT_DIM_A {
            mean_a[j] += pairs[idx].view_a[j];
        }
        for j in 0..FEAT_DIM_B {
            mean_b[j] += pairs[idx].view_b[j];
        }
    }
    for j in 0..FEAT_DIM_A {
        mean_a[j] /= n_tr as f64;
    }
    for j in 0..FEAT_DIM_B {
        mean_b[j] /= n_tr as f64;
    }
    for &idx in &order[..n_tr] {
        for j in 0..FEAT_DIM_A {
            let d = pairs[idx].view_a[j] - mean_a[j];
            std_a[j] += d * d;
        }
        for j in 0..FEAT_DIM_B {
            let d = pairs[idx].view_b[j] - mean_b[j];
            std_b[j] += d * d;
        }
    }
    for j in 0..FEAT_DIM_A {
        std_a[j] = (std_a[j] / (n_tr as f64)).sqrt().max(1e-6);
    }
    for j in 0..FEAT_DIM_B {
        std_b[j] = (std_b[j] / (n_tr as f64)).sqrt().max(1e-6);
    }

    let mut x_a_tr = vec![0.0; n_tr * FEAT_DIM_A];
    let mut x_b_tr = vec![0.0; n_tr * FEAT_DIM_B];
    for (i, &idx) in order[..n_tr].iter().enumerate() {
        for j in 0..FEAT_DIM_A {
            x_a_tr[i * FEAT_DIM_A + j] =
                ((pairs[idx].view_a[j] - mean_a[j]) / std_a[j]).clamp(-8.0, 8.0);
        }
        for j in 0..FEAT_DIM_B {
            x_b_tr[i * FEAT_DIM_B + j] =
                ((pairs[idx].view_b[j] - mean_b[j]) / std_b[j]).clamp(-8.0, 8.0);
        }
    }

    let mut x_a_te = vec![0.0; n_te * FEAT_DIM_A];
    let mut x_b_te = vec![0.0; n_te * FEAT_DIM_B];
    for (i, &idx) in order[n_tr..].iter().enumerate() {
        for j in 0..FEAT_DIM_A {
            x_a_te[i * FEAT_DIM_A + j] =
                ((pairs[idx].view_a[j] - mean_a[j]) / std_a[j]).clamp(-8.0, 8.0);
        }
        for j in 0..FEAT_DIM_B {
            x_b_te[i * FEAT_DIM_B + j] =
                ((pairs[idx].view_b[j] - mean_b[j]) / std_b[j]).clamp(-8.0, 8.0);
        }
    }

    let (_, unregularized) = train_and_eval_regime(
        "JEPA (λ=0.00, unregularized)",
        &x_a_tr,
        &x_b_tr,
        n_tr,
        &x_a_te,
        &x_b_te,
        n_te,
        latent_dim,
        0.0,
        epochs,
        32,
        101,
    );
    let (_, sigreg_mild) = train_and_eval_regime(
        "LeJEPA + SIGReg (λ=0.35)",
        &x_a_tr,
        &x_b_tr,
        n_tr,
        &x_a_te,
        &x_b_te,
        n_te,
        latent_dim,
        0.35,
        epochs,
        32,
        101,
    );
    let (_, sigreg_strong) = train_and_eval_regime(
        "LeJEPA + SIGReg (λ=0.70)",
        &x_a_tr,
        &x_b_tr,
        n_tr,
        &x_a_te,
        &x_b_te,
        n_te,
        latent_dim,
        0.70,
        epochs,
        32,
        101,
    );

    Ok(LejepaAblationReport {
        total_pairs: pairs.len(),
        train_pairs: n_tr,
        test_pairs: n_te,
        latent_dim,
        unregularized,
        sigreg_mild,
        sigreg_strong,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sigreg_analytic_gradient_matches_central_finite_differences() {
        let mut rng = Rng::new(42);
        let n = 12;
        let d = 5;
        let m = 8;
        let mut z = vec![0.0; n * d];
        for v in &mut z {
            *v = rng.next_normal() * 1.3 + 0.4;
        }
        let sketches = rng.sample_unit_sketches(m, d);
        let mut grad = vec![0.0; n * d];
        let _loss = sigreg_loss_and_grad(&z, n, d, &sketches, m, &mut grad);

        let eps = 1e-6;
        let mut dummy = vec![0.0; n * d];
        for idx in 0..(n * d) {
            let orig = z[idx];
            z[idx] = orig + eps;
            let lp = sigreg_loss_and_grad(&z, n, d, &sketches, m, &mut dummy);
            z[idx] = orig - eps;
            let lm = sigreg_loss_and_grad(&z, n, d, &sketches, m, &mut dummy);
            z[idx] = orig;
            let num = (lp - lm) / (2.0 * eps);
            assert!(
                (grad[idx] - num).abs() < 1e-6,
                "SIGReg grad mismatch at {idx}: analytic={} numeric={}",
                grad[idx],
                num
            );
        }
    }

    #[test]
    fn sigreg_prevents_collapse_and_recovers_isotropic_gaussian_linear_projection() {
        // Synthetic coupled 2-view bytecode data: `x_B = R x_A + small noise`.
        let mut rng = Rng::new(999);
        let n = 320;
        let mut rot = vec![0.0; FEAT_DIM_B * FEAT_DIM_A];
        for v in &mut rot {
            *v = rng.next_normal() * (1.0 / (FEAT_DIM_A as f64).sqrt());
        }
        let mut pairs = Vec::with_capacity(n);
        for i in 0..n {
            let mut va = [0.0; FEAT_DIM_A];
            let mut vb = [0.0; FEAT_DIM_B];
            for j in 0..FEAT_DIM_A {
                va[j] = rng.next_normal();
            }
            for r in 0..FEAT_DIM_B {
                let mut acc = 0.0;
                for c in 0..FEAT_DIM_A {
                    acc += rot[r * FEAT_DIM_A + c] * va[c];
                }
                vb[r] = acc + rng.next_normal() * 0.15;
            }
            pairs.push(BytecodePair {
                name: format!("decl_{i}"),
                decl_kind: (i % 2 + 1) as u8,
                view_a: va,
                view_b: vb,
            });
        }

        let rep = run_lejepa_ablation(&pairs, 8, 60).expect("lejepa ablation failed");
        // SIGReg MUST dramatically improve isotropic Gaussian fit & effective rank over unregularized JEPA!
        assert!(
            rep.sigreg_mild.iso_a.effective_rank > rep.unregularized.iso_a.effective_rank + 1.0
                || rep.sigreg_mild.iso_a.effective_rank >= 6.5,
            "SIGReg effective rank {:.2} should stay isotropic (unreg={:.2})",
            rep.sigreg_mild.iso_a.effective_rank,
            rep.unregularized.iso_a.effective_rank
        );
        assert!(
            rep.sigreg_mild.iso_a.epps_pulley_sigreg < rep.unregularized.iso_a.epps_pulley_sigreg,
            "SIGReg Epps-Pulley {:.4} must beat unregularized {:.4}",
            rep.sigreg_mild.iso_a.epps_pulley_sigreg,
            rep.unregularized.iso_a.epps_pulley_sigreg
        );
        assert!(
            rep.sigreg_mild.anomaly_auroc > 0.90,
            "SIGReg LeJEPA anomaly AUROC {:.3} must exceed 0.90",
            rep.sigreg_mild.anomaly_auroc
        );
    }
}
