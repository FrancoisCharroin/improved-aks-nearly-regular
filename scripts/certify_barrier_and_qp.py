"""Comprehensive Certification Script for:
  - Theorem 3: Variational Box-QP + Envelope Regularization (Steps 1-4) & Unbalanced Bipartite Comparison
  - Theorem 4: Conditionally Negative-Definite (CND) Barrier Theorems:
      (a) Elementary gamma = 1 Interval Barrier W_{abs,t} on [0, 1]
      (b) Periodic Circle T = R/Z Barriers:
          - Periodic distance K_gamma^T = d_T(x, y)^gamma - c_gamma (Fourier signs, gamma = 1 anomaly, eps_0 cap)
          - Periodic Riesz kernel G_s (exact airtight eps_0 cap + Getoor/concavity eps_frac lower bound)
      (c) Finite-Graph Transfer (cell-averaged W-random graphs G_n)
  - Proposition 5: Two-Sided Subgraph Density Increment Oscillation Barrier (4^L and fractal graphon)

Run from workspace root:
    python scripts/certify_barrier_and_qp.py
Exit code 0 iff ALL assertions pass with 0 violations.
"""
import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog, minimize
from scipy.special import gammaincc, zeta


# =============================================================================
# Helper routines (100% self-contained, relative-path free)
# =============================================================================

def make_gnp(n, p, rng):
    M = rng.random((n, n))
    A = np.triu((M < p).astype(np.int8), 1)
    return A + A.T


def make_unbal_bip(n, delta):
    n1 = int(round((0.5 - delta) * n))
    A = np.zeros((n, n), dtype=np.int8)
    A[:n1, n1:] = 1
    A[n1:, :n1] = 1
    return A, n1, n - n1


def project_capped_simplex(v, target, tol=1e-12):
    lo = float(v.min() - 1.0)
    hi = float(v.max())
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if float(np.clip(v - mid, 0.0, 1.0).sum()) > target:
            lo = mid
        else:
            hi = mid
        if hi - lo < tol:
            break
    return np.clip(v - 0.5 * (lo + hi), 0.0, 1.0)


def pairwise_ascent_box_qp(A, w0, max_iters=6000, tol=1e-11):
    w = w0.astype(float).copy()
    g = A @ w
    for _ in range(max_iters):
        can_inc = w < 1.0 - 1e-12
        can_dec = w > 1e-12
        if not (can_inc.any() and can_dec.any()):
            break
        gi = np.where(can_inc, g, -np.inf)
        gj = np.where(can_dec, g, np.inf)
        i = int(np.argmax(gi))
        j = int(np.argmin(gj))
        diff = g[i] - g[j]
        if diff <= tol or i == j:
            break
        t_cap = min(1.0 - w[i], w[j])
        aij = float(A[i, j])
        t = t_cap if aij <= 0.0 else min(t_cap, diff / (2.0 * aij))
        if t <= 1e-15:
            break
        w[i] += t
        w[j] -= t
        g += t * (A[:, i] - A[:, j])
    return w, 0.5 * float(w @ (A @ w))


def solve_box_qp(A, target, rng, warm=None, n_restarts=6):
    m = A.shape[0]
    Af = A.astype(float)
    degs = Af.sum(axis=1)
    starts = [np.full(m, target / m)]
    if warm is not None:
        ws = float(warm.sum())
        if ws > 0 and target <= ws:
            starts.append(np.clip((target / ws) * warm, 0.0, 1.0))
        starts.append(project_capped_simplex(warm, target))
    order = np.argsort(-degs)
    w_top = np.zeros(m)
    k = int(math.floor(target))
    w_top[order[:k]] = 1.0
    if k < m:
        w_top[order[k]] = target - k
    starts.append(w_top)
    for _ in range(n_restarts):
        starts.append(project_capped_simplex(rng.random(m), target))
    best_val, best_w = -1.0, None
    for s in starts:
        w, val = pairwise_ascent_box_qp(Af, s)
        if val > best_val:
            best_val, best_w = val, w
    return best_w, best_val


def graphon_box_qp_g(W, pi, gamma, rng, n_rand=3):
    """Maximize x^T W x / gamma^2 over 0 <= x <= pi, sum(x) = gamma."""
    K = len(pi)
    diag = np.diag(W)
    a2 = 0.5 * (diag[:, None] + diag[None, :] - 2.0 * W)
    np.fill_diagonal(a2, 0.0)
    neg = a2 < -1e-15
    den = np.where(neg, -2.0 * a2, 1.0)

    def ascent(x0):
        x = x0.copy()
        g = W @ x
        for _ in range(260):
            t_cap = np.minimum((pi - x)[:, None], x[None, :])
            np.fill_diagonal(t_cap, 0.0)
            b1 = g[:, None] - g[None, :]
            t_opt = np.where(neg, np.clip(b1 / den, 0.0, t_cap), t_cap)
            gains = np.where(t_cap > 1e-13, b1 * t_opt + a2 * t_opt * t_opt, -1.0)
            i, j = divmod(int(np.argmax(gains)), K)
            if gains[i, j] <= 1e-14:
                break
            t = float(t_opt[i, j])
            x[i] += t
            x[j] -= t
            g += t * (W[:, i] - W[:, j])
        return x, float(x @ (W @ x))

    def proj(v):
        lo, hi = float((v - pi).min() - 1.0), float(v.max() + 1.0)
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if float(np.clip(v - mid, 0.0, pi).sum()) > gamma:
                lo = mid
            else:
                hi = mid
        return np.clip(v - 0.5 * (lo + hi), 0.0, pi)

    starts = [gamma * pi]
    x_top = np.zeros(K)
    rem = gamma
    for idx in np.argsort(-(W @ pi)):
        take = min(float(pi[idx]), rem)
        x_top[idx] = take
        rem -= take
        if rem <= 1e-14:
            break
    starts.append(x_top)
    for _ in range(n_rand):
        starts.append(proj(rng.random(K) * pi))
    best_q, best_x = -1.0, None
    for s in starts:
        x, q = ascent(s)
        if q > best_q:
            best_q, best_x = q, x
    return best_q / (gamma * gamma), best_x


def min_spread_lp_on_support(W, pi, S_idx, alpha):
    """Exact LP minimizing Delta D = (max_S D - min_S D) over 0 <= x_i <= pi_i on S, sum x = alpha."""
    if float(pi[S_idx].sum()) < alpha - 1e-12:
        return None, None
    m = len(S_idx)
    Ws = W[np.ix_(S_idx, S_idx)]
    c = np.zeros(m + 2)
    c[m] = -1.0
    c[m + 1] = 1.0
    A_ub = np.zeros((2 * m, m + 2))
    b_ub = np.zeros(2 * m)
    A_ub[:m, :m] = -Ws
    A_ub[:m, m] = 1.0
    A_ub[m:, :m] = Ws
    A_ub[m:, m + 1] = -1.0
    A_eq = np.zeros((1, m + 2))
    A_eq[0, :m] = 1.0
    b_eq = np.array([alpha])
    bounds = [(0.0, float(pi[i])) for i in S_idx] + [(-2.0, 2.0), (-2.0, 2.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        return None, None
    return max(0.0, float(res.fun) / alpha), res.x[:m]


def eval_Gs_exact(z_arr, gamma):
    """Machine-precision Ewald evaluation of periodic Riesz kernel G_s(z) = -sum_{n!=0} e^{2pi i n z}/|2pi n|^{1+gamma}."""
    z_raw = np.abs(np.asarray(z_arr, dtype=float)) % 1.0
    z = np.minimum(z_raw, 1.0 - z_raw)
    if abs(gamma - 1.0) < 1e-12:
        return 0.5 * z - 0.5 * z * z - 1.0 / 12.0
    s = 0.5 * (1.0 + gamma)
    T = 0.25
    a = 0.5 * gamma
    b = 0.25 * (z ** 2)
    I0 = (1.0 / (2.0 * math.sqrt(math.pi) * a)) * (
        (T ** a) * np.exp(-b / T) - (b ** a) * math.gamma(1.0 - a) * gammaincc(1.0 - a, b / T)
    )
    I_const = -(T ** s) / s
    u_nodes, u_wts = np.polynomial.legendre.leggauss(32)
    u = 0.5 * (u_nodes + 1.0)
    wu = 0.5 * u_wts
    t_lo = T * (u ** 2)
    th_nz = np.zeros((len(z), len(u)))
    for m in (-4, -3, -2, -1, 1, 2, 3, 4):
        th_nz += np.exp(-((z[:, None] + m) ** 2) / (4.0 * t_lo[None, :]))
    th_nz /= np.sqrt(4.0 * math.pi * t_lo[None, :])
    I_lo_nz = ((2.0 * T * u * (t_lo ** (s - 1.0)) * wu)[None, :] * th_nz).sum(axis=1)
    t_hi = T / u
    th_hi = np.zeros((len(z), len(u)))
    for n in range(1, 10):
        th_hi += 2.0 * np.exp(-4.0 * (math.pi ** 2) * (n ** 2) * t_hi[None, :]) * np.cos(2.0 * math.pi * n * z[:, None])
    I_hi = (((T ** s) * (u ** (-s - 1.0)) * wu)[None, :] * th_hi).sum(axis=1)
    return -(I0 + I_const + I_lo_nz + I_hi) / math.gamma(s)


def riesz_closed_form_constants(gamma, gamma0=0.25):
    """Exact closed-form constants for Theorem 4(b) periodic Riesz barrier W_{s,t}^T."""
    s = 0.5 * (1.0 + gamma)
    zv = float(zeta(1.0 + gamma))
    G0 = -2.0 * zv / ((2.0 * math.pi) ** (1.0 + gamma))
    G_half = 2.0 * (1.0 - 2.0 ** (-gamma)) * zv / ((2.0 * math.pi) ** (1.0 + gamma))
    lam = 0.25 / abs(G0)  # guarantees lam * |G_s| <= 1/4, hence W in [0, 1] for all t <= 1/8
    C_eps0 = (
        (4.0 * (1.0 + gamma) / (gamma * (gamma0 ** (gamma / (1.0 + gamma)))))
        * ((16.0 / (math.pi * (2.0 - gamma) * lam)) ** (1.0 / (1.0 + gamma)))
    )
    t_cap = math.pi * (2.0 - gamma) * lam / (16.0 * gamma0 * (4.0 ** (1.0 + gamma)))
    if abs(gamma - 1.0) < 1e-12:
        # At gamma = 1, G_1''(z) = -1 on (0, 1) => exact Delta D >= 2 * alpha * t for t <= lam / 64
        return {
            "gamma": gamma, "s": s, "G0": G0, "G_half": G_half, "lam": lam,
            "C_eps0": C_eps0, "t_cap": t_cap, "c_LB": 2.0, "alpha_exp": 1.0,
            "t_one": lam / 64.0,
        }
    c_s = (2.0 ** (2 * s)) * s * math.gamma(s + 0.5) / (math.sqrt(math.pi) * math.gamma(1.0 - s))
    kappa_s = math.sqrt(math.pi) / ((2.0 ** (2 * s)) * math.gamma(1.0 + s) * math.gamma(0.5 + s))
    Lambda_s = 1.0 + (c_s * kappa_s) / (s * (2.0 ** (2 * s)))
    kappa_til = kappa_s / Lambda_s
    K0 = c_s * kappa_til / (s * (2.0 ** (1.0 + 3.0 * s)))
    K1 = (1.0 - 2.0 ** (-s)) * K0
    CM = max(1.0, 0.5 * K1 * (4.0 ** s))
    c_gap = kappa_til * (K1 ** 2) / (4.0 * CM)
    A_gam = (1.0 - s) * (2.0 ** (2.0 - 2.0 * s)) * math.gamma(1.5 - s) / (math.sqrt(math.pi) * math.gamma(s))
    B_gam = A_gam * 2.0 * ((2.0 ** (2.0 - gamma)) + (2.0 ** (1.0 - gamma)) / (1.0 - gamma))
    L_small = (
        (4.0 * (3.0 ** gamma) / (gamma * (1.0 - gamma)) + 4.0 / (1.0 - gamma)) * A_gam
        + 7.0 * B_gam * (0.25 ** (1.0 - gamma))
    )
    L_large = 4.0 * (G_half - G0) * (4.0 ** gamma)
    L_gam = max(L_small, L_large, (2.0 ** (1.0 + gamma)) * (G_half - G0))
    Gam_gam = ((1.0 + gamma) / gamma) ** (gamma / (1.0 + gamma)) * ((L_gam / c_gap) ** (1.0 / (1.0 + gamma)))
    c_LB = 2.0 / (1.0 + Gam_gam)
    t_one = lam * c_gap * (1.0 + Gam_gam) / (2.0 ** (2.0 + gamma))
    return {
        "gamma": gamma, "s": s, "G0": G0, "G_half": G_half, "lam": lam,
        "c_s": c_s, "kappa_s": kappa_s, "Lambda_s": Lambda_s, "kappa_til": kappa_til,
        "K1": K1, "CM": CM, "c_gap": c_gap, "A_gam": A_gam, "L_gam": L_gam,
        "Gam_gam": Gam_gam, "c_LB": c_LB, "alpha_exp": 2.0 / (1.0 + gamma),
        "C_eps0": C_eps0, "t_cap": t_cap, "t_one": t_one,
    }


# =============================================================================
# SUITE 1: Theorem 3 (Box-QP Steps 1-4 + Unbalanced Bipartite Comparison)
# =============================================================================

def certify_theorem3(rng):
    print("=" * 78)
    print("SUITE 1: THEOREM 3 (BOX-QP + ENVELOPE STEPS 1-4 & UNBALANCED BIPARTITE)")
    print("=" * 78)

    # 1A. 500 randomized trials of exact Step 1, Step 2 KKT, and Step 3 identities
    n_trials = 500
    max_err_bern = 0.0
    max_err_peel = 0.0
    max_kkt_viol = 0.0
    max_overshoot_excess = 0.0

    for tr in range(n_trials):
        m = int(rng.integers(24, 52))
        p_gen = float(rng.uniform(0.20, 0.85))
        A = make_gnp(m, p_gen, rng).astype(float)
        if A.sum() < 6:
            continue

        # Step 1 exact cancellation: E[S(S-1)] = W^2 - sum w_v^2 <= (1-1/m)W^2 and g(1)=(1-1/m)p'
        w = rng.uniform(0.0, 1.0, size=m)
        W = float(w.sum())
        e_s_sm1 = W * W + float(np.sum(w * (1.0 - w))) - W
        exact_rhs = W * W - float(np.sum(w * w))
        max_err_bern = max(max_err_bern, abs(e_s_sm1 - exact_rhs))
        assert exact_rhs <= (1.0 - 1.0 / m) * W * W + 1e-10
        p_prime = float(A.sum() / (m * (m - 1)))
        g1 = float(A.sum() / (m * m))
        max_err_bern = max(max_err_bern, abs(g1 - (1.0 - 1.0 / m) * p_prime))

        # Step 2 non-convex KKT at non-integer gamma * m
        gamma = float(rng.uniform(0.52, 0.92))
        target = math.floor(gamma * m) + 0.5
        if target >= m:
            target = m - 0.5
        w_star, H_val = solve_box_qp(A, target, rng, n_restarts=3)
        Aw = A @ w_star
        supp = w_star > 1e-8
        interior = (w_star > 1e-6) & (w_star < 1.0 - 1e-6)
        assert interior.any(), "Non-integer target must have an interior coordinate!"
        W_star = float(w_star.sum())
        mu = float(w_star @ Aw) / W_star
        if mu <= 1e-12:
            continue
        lam = float(np.median(Aw[interior]))
        # Check all interior coordinates share common value lam, and Aw >= lam on supp
        kkt_viol = max(
            float(np.max(np.abs(Aw[interior] - lam))) / mu,
            max(0.0, float(lam - Aw[supp].min()) / mu),
        )
        max_kkt_viol = max(max_kkt_viol, kkt_viol)
        assert kkt_viol < 1e-5, f"KKT violation: {kkt_viol}"
        beta = max(0.0, (mu - lam) / mu)

        # Step 3 trim B + telescoping peeling T + exact linear eta' cancellation + discrete overshoot
        delta1 = float(rng.uniform(0.06, 0.25))
        delta2 = float(rng.uniform(0.10, 0.35))
        B_mask = supp & (Aw > (1.0 + delta1) * mu)
        V1_mask = supp & (~B_mask)
        wB = np.where(B_mask, w_star, 0.0)
        wV1 = np.where(V1_mask, w_star, 0.0)
        eta_p = float(wB.sum()) / W_star
        assert eta_p <= beta / (delta1 + beta) + 1e-7
        lhs_trim = float(wV1 @ (A @ wB) + 0.5 * (wB @ (A @ wB)))
        rhs_trim = float(w_star @ (A @ wB))
        assert lhs_trim <= rhs_trim + 1e-9
        assert rhs_trim <= ((1.0 - beta) * eta_p + beta) * W_star * mu + 1e-6

        # Sequential peeling stopping at first s = eta' + tau >= delta2
        S_mask = V1_mask.copy()
        peel_sum = 0.0
        T_list = []
        hit_cutoff = False
        while S_mask.any():
            wS_cur = np.where(S_mask, w_star, 0.0)
            dS = A @ wS_cur
            idx_s = np.where(S_mask)[0]
            low = idx_s[dS[idx_s] < (1.0 - delta2) * mu]
            if len(low) == 0:
                break
            v = int(low[0])
            peel_sum += w_star[v] * float(dS[v])
            S_mask[v] = False
            T_list.append(v)
            s_cur = eta_p + float(w_star[T_list].sum()) / W_star
            if s_cur >= delta2:
                hit_cutoff = True
                break

        wS = np.where(S_mask, w_star, 0.0)
        wT = wV1 - wS
        lhs_peel = float(wS @ (A @ wT) + 0.5 * (wT @ (A @ wT)))
        max_err_peel = max(max_err_peel, abs(lhs_peel - peel_sum))
        assert abs(lhs_peel - peel_sum) < 1e-8
        tau = float(wT.sum()) / W_star
        s_tot = eta_p + tau
        if hit_cutoff and eta_p < delta2:
            # Exact discrete overshoot bound: delta2 <= s_tot < delta2 + 1/W_star
            overshoot = s_tot - delta2
            max_overshoot_excess = max(max_overshoot_excess, overshoot - 1.0 / W_star)
            assert overshoot <= 1.0 / W_star + 1e-12
        WS = float(wS.sum())
        if WS > 1e-6 and len(T_list) > 0:
            g_star = float(w_star @ Aw) / (W_star * W_star)
            ratio_obs = float(wS @ (A @ wS)) / (WS * WS)
            num_exact = 2.0 * delta2 * s_tot - s_tot * s_tot - 2.0 * (delta2 - beta) * eta_p - 2.0 * beta
            ratio_lb = (1.0 + num_exact / ((1.0 - s_tot) ** 2)) * g_star
            assert ratio_obs >= ratio_lb - 1e-6
            # Also check simplified bound when delta2 >= beta: 2(delta2-beta)*eta' + 2*beta <= 2*beta*(delta1+delta2)/(delta1+beta)
            if delta2 >= beta:
                num_simp = 2.0 * delta2 * s_tot - s_tot * s_tot - 2.0 * beta * (delta1 + delta2) / (delta1 + beta)
                assert num_exact >= num_simp - 1e-8

    # 1B. Non-asymptotic Step 1 Hoeffding threshold & Step 4 Chernoff upper-tail constant 1/3
    for c0 in [0.05, 0.1, 0.25]:
        for eta in [1e-2, 1e-4, 1e-6]:
            m_req = math.ceil((4.0 * math.log(1.0 / c0) + math.log(1.0 / (2.0 * eta))) / (c0 * c0))
            tail = 0.5 * (m_req ** 2) * math.exp(-2.0 * (c0 ** 2) * m_req)
            assert tail < eta, f"Hoeffding threshold failed: {tail} >= {eta}"
    for d in np.linspace(1e-4, 1.0, 2000):
        assert (1.0 + d) * math.log(1.0 + d) - d >= (d * d) / 3.0 - 1e-15

    # 1C. Envelope integral identity & C_QP(a) -> 27/4 = 6.75 as a -> 1^-
    A_env = make_gnp(80, 0.5, rng).astype(float)
    gammas = np.linspace(0.5, 1.0, 41)
    targets = [math.floor(g * 80) + 0.35 if 0 < i < 40 and abs(g * 80 - round(g * 80)) < 0.08 else g * 80
               for i, g in enumerate(gammas)]
    targets[-1] = 80.0
    gammas = np.array(targets) / 80.0
    g_vals = np.zeros(len(gammas))
    beta_vals = np.zeros(len(gammas))
    warm = None
    for k in range(len(gammas) - 1, -1, -1):
        if k == len(gammas) - 1:
            w, val = np.ones(80), 0.5 * float(A_env.sum())
        else:
            w, val = solve_box_qp(A_env, targets[k], rng, warm=warm, n_restarts=5)
        warm = w
        g_vals[k] = 2.0 * val / (targets[k] ** 2)
        Aw = A_env @ w
        mu = 2.0 * val / targets[k]
        inter = (w > 1e-5) & (w < 1.0 - 1e-5)
        lam = float(np.median(Aw[inter])) if inter.any() else float(Aw[w > 1e-7].min())
        beta_vals[k] = max(0.0, (mu - lam) / mu)
    assert int(np.sum(np.diff(g_vals) > 1e-5)) == 0, "g(gamma) monotonicity violated!"
    env_lhs = float(np.trapezoid(beta_vals / gammas, gammas))
    env_rhs = 0.5 * math.log(g_vals[0] / g_vals[-1])
    assert abs(env_lhs - env_rhs) / max(1e-6, env_rhs) < 0.03

    # Exact C_QP(a) -> 27/4 = 6.75 convergence
    c_vals = []
    for a in [0.5, 0.8, 0.95, 0.99, 0.9999]:
        L = math.log(1.0 / a)
        res = minimize(lambda z: (L + 1.0 / z[0]) / ((1.0 - z[0]) ** 2), [0.33], bounds=[(0.05, 0.95)])
        c_vals.append((a, float(res.fun)))
    assert abs(c_vals[-1][1] - 6.75) < 5e-4

    # 1D. Quantitative Comparison: Unbalanced Bipartite K_{(1/2-delta)n, (1/2+delta)n}
    print(f"  [PASS] 500 random trials: max_err_bern={max_err_bern:.2e}, max_err_peel={max_err_peel:.2e}, "
          f"max_kkt_viol={max_kkt_viol:.2e}, max_overshoot_excess={max_overshoot_excess:.2e}")
    print(f"  [PASS] Envelope integral (n=80): LHS={env_lhs:.5f} vs RHS={env_rhs:.5f}; "
          f"C_QP(a->1)={[(a, round(c, 4)) for a, c in c_vals]}")
    print("  Unbalanced Bipartite Comparison K_{(1/2-delta)n, (1/2+delta)n} (n=200):")
    n_bip = 200
    for delta in [0.05, 0.10, 0.15, 0.20]:
        A_b, n1, n2 = make_unbal_bip(n_bip, delta)
        eps0_exact = (4.0 * delta * delta) / (1.0 - 4.0 * delta * delta)
        # Box-QP at gamma* = (2*n1 - 0.5)/n_bip < 1 - 2*delta (strictly in flat plateau where beta*=0!)
        target_b = 2.0 * n1 - 0.5
        w_qp, _ = solve_box_qp(A_b.astype(float), target_b, rng, n_restarts=6)
        Aw_b = A_b.astype(float) @ w_qp
        supp_b = w_qp > 1e-7
        frac_ratio = float(Aw_b[supp_b].max() / Aw_b[supp_b].min())
        assert abs(frac_ratio - 1.0) < 1e-6, f"Box-QP should recover exact 1.000 on K_{{n1,n2}}, got {frac_ratio}"
        # Best of 30 Bernoulli roundings
        best_r = float("inf")
        for _ in range(30):
            R_idx = np.where(rng.random(n_bip) < w_qp)[0]
            if len(R_idx) >= 2:
                dR = A_b[np.ix_(R_idx, R_idx)].sum(axis=1)
                if dR.min() > 0:
                    best_r = min(best_r, float(dR.max() / dR.min()))
        # Unweighted high-trim + low-peel (q = 0.5, a_aks = 0.4859 -> u = ceil(0.5*sqrt(eps0)*n))
        u_trim = max(1, int(math.ceil(0.5 * math.sqrt(eps0_exact) * n_bip)))
        # All top-degree vertices lie in the SMALLER part A (degree n2 > n1)!
        R_trim_exact = n2 / (n1 - u_trim)
        degs_b = A_b.sum(axis=1)
        ord_b = np.argsort(-degs_b)
        H_mask = np.ones(n_bip, dtype=bool)
        H_mask[ord_b[:u_trim]] = False
        dbar_b = float(A_b.sum() / n_bip)
        thresh_b = (1.0 - 2.06 * math.sqrt(eps0_exact)) * dbar_b
        while H_mask.sum() > 2:
            h_idx = np.where(H_mask)[0]
            dh = A_b[np.ix_(h_idx, h_idx)].sum(axis=1)
            bad = h_idx[dh < thresh_b]
            if len(bad) == 0:
                break
            H_mask[bad[0]] = False
        h_idx = np.where(H_mask)[0]
        dh_fin = A_b[np.ix_(h_idx, h_idx)].sum(axis=1)
        if dh_fin.min() == 0:
            unw_str = f"COLLAPSED_EMPTY (k={len(h_idx)}, min_deg=0)"
        else:
            r_unw = float(dh_fin.max() / dh_fin.min())
            assert abs(r_unw - R_trim_exact) < 1e-9
            assert r_unw > 1.0 + 4.0 * delta / (1.0 - 2.0 * delta)
            unw_str = f"k={len(h_idx)}, R={r_unw:.4f} (exact {R_trim_exact:.4f} > 1+{4*delta/(1-2*delta):.3f})"
        print(f"    delta={delta:.2f} (eps0={eps0_exact:.4f}): Box-QP fracR={frac_ratio:.6f} (mass={target_b/n_bip:.3f}, "
              f"BernR={best_r:.4f}) | Unweighted: {unw_str}")


# =============================================================================
# SUITE 2: Theorem 4(a) & 4(b) (Interval W_{abs,t} + Circle T d_T^gamma & Riesz G_s)
# =============================================================================

def certify_theorem4_ab(rng):
    print("\n" + "=" * 78)
    print("SUITE 2: THEOREM 4(a)-(b) (CND BARRIERS ON [0, 1] AND CIRCLE T = R/Z)")
    print("=" * 78)

    # --- 2A. Part (a): Elementary gamma = 1 Interval Barrier W_{abs,t} on [0, 1] ---
    print("  [Part (a)] Elementary gamma = 1 Interval Barrier W_{abs,t} on [0, 1]:")
    # Verify exact range of K_reg(x, y) = |x-y| - (x^2-x) - (y^2-y) - 2/3 in [-2/3, 1/3]
    grid = np.linspace(0.0, 1.0, 401)
    Kreg_dense = np.abs(grid[:, None] - grid[None, :]) - (grid[:, None] ** 2 - grid[:, None]) - (grid[None, :] ** 2 - grid[None, :]) - 2.0 / 3.0
    assert abs(Kreg_dense.min() + 2.0 / 3.0) < 1e-12
    assert abs(Kreg_dense.max() - 1.0 / 3.0) < 1e-12

    # Verify eps0 exact closed form and eps_frac lower bound on K=128 cell-averaged grid
    K = 128
    lam = 0.35
    gamma0 = 0.25
    # Exact analytical cell-average of K_reg(x, y) = |x-y| - (x^2-x) - (y^2-y) - 2/3 over [i/K,(i+1)/K] x [j/K,(j+1)/K]:
    # Off-diagonal avg of |x-y| is |x_i - x_j|; diagonal avg is (1/K)/3; avg of x^2 - x is x_i^2 - x_i + 1/(12 K^2).
    h_cell = 1.0 / K
    x_mid = (np.arange(K) + 0.5) * h_cell
    D_cell = np.abs(x_mid[:, None] - x_mid[None, :])
    np.fill_diagonal(D_cell, h_cell / 3.0)
    q_cell = x_mid ** 2 - x_mid + (h_cell ** 2) / 12.0
    Kr_avg = D_cell - q_cell[:, None] - q_cell[None, :] - 2.0 / 3.0
    pi = np.ones(K) / K
    s_int = np.where(x_mid > 0.5, 1.0, -1.0)
    assert np.max(np.abs(Kr_avg @ pi)) < 1e-14, "Cell-averaged K_reg must have zero row mean!"

    for t in [0.04, 0.02, 0.01, 0.005]:
        assert (2.0 / 3.0) * lam + 2.0 * t <= 0.5 + 1e-12
        assert t <= lam / 8.0 + 1e-12
        W = 0.5 + lam * Kr_avg + t * (s_int[:, None] + s_int[None, :])
        assert W.min() >= 0.0 and W.max() <= 1.0
        gq, _ = graphon_box_qp_g(W, pi, gamma0, rng, n_rand=3)
        e0_obs = gq / 0.5 - 1.0
        e0_theo = (16.0 / 3.0) * math.sqrt(2.0 * (1.0 - gamma0) / lam) * (t ** 1.5)
        assert e0_obs <= e0_theo + 1e-6, f"eps0 exceeded exact theorem bound: {e0_obs} > {e0_theo}"
        assert abs(e0_obs - e0_theo) / e0_theo < 0.02, f"eps0 did not match exact formula closely: {e0_obs} vs {e0_theo}"

        # Check both straddling gapped supports AND strictly one-sided support at alpha = 0.50
        alpha = 0.50
        e0_alpha = (16.0 / 3.0) * math.sqrt(2.0 * (1.0 - alpha) / lam) * (t ** 1.5)
        best_dD = 1e9
        for g in range(0, K // 4, 2):
            S = list(range(0, K // 2 - g)) + list(range(K // 2 + g, K))
            dD, _ = min_spread_lp_on_support(W, pi, S, alpha)
            if dD is not None and dD < best_dD:
                best_dD = dD
        # One-sided support [K//2, K)
        dD_onesided, _ = min_spread_lp_on_support(W, pi, list(range(K // 2, K)), alpha)
        lb_onesided = lam * alpha / (4.0 * (1.0 - alpha))
        # On discrete K=128 grid allow tiny O(1/K) discretization tolerance <= 2*lam/K
        assert dD_onesided >= lb_onesided - 2.0 * lam / K
        assert best_dD >= 2.0 * alpha * t - 2.0 * lam / K
        ef_lb = 4.0 * alpha * t / (1.0 + e0_alpha)
        print(f"    t={t:.4f}: W in [{W.min():.3f},{W.max():.3f}] | e0_obs={e0_obs:.6f} vs theo={e0_theo:.6f} | "
              f"dD(0.5)={best_dD:.5f} (cont_LB={2*alpha*t:.5f}), onesided={dD_onesided:.5f} (LB={lb_onesided:.5f}), "
              f"ef_LB={ef_lb:.5f}")

    # --- 2B. Part (b1): Circle T Periodic Distance d_T(x, y)^gamma Audit ---
    print("  [Part (b1)] Circle T Periodic Distance K_gamma^T = d_T(x, y)^gamma - c_gamma:")
    for gamma in [1.0, 0.75, 0.5, 0.25, 0.1]:
        c_gam = (2.0 ** (-gamma)) / (gamma + 1.0)
        k_min = -c_gam
        k_max = gamma * (2.0 ** (-gamma)) / (gamma + 1.0)
        # Verify exact Fourier coefficients k_hat(n) = 2 * int_0^{1/2} z^gamma cos(2*pi*n*z) dz for n=1..12
        c_lo = gamma * (2.0 ** (1.0 - gamma)) * (1.0 - 2.0 ** (gamma - 1.0)) / (math.pi ** 2)
        c_hi = gamma * (2.0 ** (-gamma)) / (1.0 + gamma)
        for n_mode in range(1, 13):
            # Exact integration by parts formula: -2*gamma/(2*pi*n)^{1+gamma} * int_0^{pi*n} u^{gamma-1} sin u du
            # Compute piecewise over half-periods for machine precision!
            alt_sum = 0.0
            for j in range(n_mode):
                val_j, _ = quad(lambda v, j0=j: ((j0 * math.pi + v) ** (gamma - 1.0)) * math.sin(v), 0.0, math.pi)
                alt_sum += ((-1.0) ** j) * val_j
            khat = -(2.0 * gamma / ((2.0 * math.pi * n_mode) ** (1.0 + gamma))) * alt_sum
            if abs(gamma - 1.0) < 1e-12:
                if n_mode % 2 == 0:
                    assert abs(khat) < 1e-13, f"Even mode at gamma=1 must vanish, got {khat}"
                else:
                    assert abs(khat + 1.0 / ((math.pi * n_mode) ** 2)) < 1e-13
            else:
                assert khat < 0.0, f"Fourier coeff not negative at gamma={gamma}, n={n_mode}: {khat}"
                ub_mag = c_hi / (n_mode ** (1.0 + gamma))
                lb_mag = c_lo / (n_mode ** (1.0 + gamma))
                assert lb_mag <= -khat <= ub_mag + 1e-14, f"Bracket failed at gamma={gamma}, n={n_mode}"
        print(f"    gamma={gamma:.2f}: range=[{k_min:.4f}, {k_max:.4f}], Fourier modes n=1..12 verified "
              f"({'odd=-1/(pi*n)^2, even=0' if gamma == 1.0 else f'ALL < 0 in [-{c_hi:.4f}, -{c_lo:.4f}]/n^{1+gamma:.2f}'})")

    # Also verify eps0 upper bound on W_{gamma,t}^T (periodic distance d_T^gamma) for gamma in {0.75, 0.5, 0.25, 0.1}
    K_d = 96
    x_d = (np.arange(K_d) + 0.5) / K_d
    pi_d = np.ones(K_d) / K_d
    s_d = np.where(x_d < 0.5, 1.0, -1.0)
    diff_d = np.abs(x_d[:, None] - x_d[None, :])
    d_per = np.minimum(diff_d, 1.0 - diff_d)
    for gamma in [0.75, 0.5, 0.25, 0.1]:
        c_gam = (2.0 ** (-gamma)) / (gamma + 1.0)
        lam_d = 0.25 / c_gam  # guarantees lam_d * |K_gamma^T| <= 1/4 => W in [0, 1] for t <= 1/8
        c_lo = gamma * (2.0 ** (1.0 - gamma)) * (1.0 - 2.0 ** (gamma - 1.0)) / (math.pi ** 2)
        # From trapezoid proof with |k_hat(n)| >= c_lo * n^{-(1+gamma)}:
        # B_d = (16 / (pi^2 * lam_d * c_lo * gamma * (2-gamma) * (2*pi)^gamma)) * t^2
        # Let's use exact: sum_{n>=1,odd} 8/(pi^2 * lam_d * c_lo) * n^{gamma-1} * sinc^2(2pi n delta)
        # <= 16 / (pi^2 * lam_d * c_lo * gamma * (2-gamma) * (2*pi*delta)^gamma)
        B_coeff = 16.0 / ((math.pi ** 2) * lam_d * c_lo * gamma * (2.0 - gamma) * ((2.0 * math.pi) ** gamma))
        gamma0_d = 0.25
        # min_delta (2*t/gamma0 * delta + B_coeff * t^2 * delta^{-gamma}), multiply by 2 for eps0 = (g-0.5)/0.5
        t_cap_d = (2.0 / (gamma0_d * gamma * B_coeff)) * (0.25 ** (1.0 + gamma))
        C_e0_d = 2.0 * ((1.0 + gamma) / gamma) * ((2.0 / gamma0_d) ** (gamma / (1.0 + gamma))) * ((gamma * B_coeff) ** (1.0 / (1.0 + gamma)))
        t_d = min(0.01, 0.8 * t_cap_d)
        Kd_mat = (d_per ** gamma) - c_gam
        Kd_mat -= Kd_mat.mean(axis=1, keepdims=True)
        Wd = 0.5 + lam_d * Kd_mat + t_d * (s_d[:, None] + s_d[None, :])
        assert Wd.min() >= 0.0 and Wd.max() <= 1.0
        gq_d, _ = graphon_box_qp_g(Wd, pi_d, gamma0_d, rng, n_rand=3)
        e0_d_obs = gq_d / 0.5 - 1.0
        e0_d_ub = C_e0_d * (t_d ** ((2.0 + gamma) / (1.0 + gamma)))
        assert e0_d_obs <= e0_d_ub + 1e-9
        print(f"    d_T^{gamma:.2f} cap check: lam={lam_d:.3f}, t={t_d:.4f}, W in [{Wd.min():.3f},{Wd.max():.3f}], "
              f"e0_obs={e0_d_obs:.6f} <= e0_ub={e0_d_ub:.6f}")

    # Verify gamma = 1 Torus Two-Spike Counterexample (Delta D = O(alpha * t^2 / lam) << eps0 = Theta(t^{3/2}))
    lam_t1 = 0.25
    alpha_t1 = 0.50
    g0 = 0.08
    w0 = alpha_t1 / (1.0 - 4.0 * g0)  # 0.735294...
    dw = 1.0 - w0                     # 0.264705..., so w in [w0-dw, w0+dw] = [0.471, 1.0] subset [0, 1]!
    quad_const = alpha_t1 / (4.0 * lam_t1 * dw * g0 * g0)
    print(f"    [Torus gamma=1 Anomaly Check] Explicit 2-spike on W_{{1,t}}^T (g0={g0}, w0={w0:.3f}, dw={dw:.3f}):")
    prev_ratio_32 = float("inf")
    for t in [1e-3, 1e-4, 1e-5, 1e-6]:
        rhs_q = alpha_t1 * t / (lam_t1 * 2.0 * dw)
        eta = -g0 + math.sqrt(g0 * g0 + rhs_q)
        assert eta < 0.25 - g0
        # Verify by exact quadrature at x = g0 (max on I_+), x = g0 + eta (flat interior), x = 0.25 (midpoint)
        def eval_K1_v(x_pt):
            i1, _ = quad(lambda y: (abs(x_pt - y) - 0.25) * 2.0 * dw, g0, g0 + eta)
            i2, _ = quad(lambda y: (abs(x_pt - y) - 0.25) * 2.0 * dw, 0.5 - g0 - eta, 0.5 - g0)
            return lam_t1 * (i1 + i2) / alpha_t1
        D_edge = t + eval_K1_v(g0)
        D_int1 = t + eval_K1_v(g0 + eta)
        D_mid = t + eval_K1_v(0.25)
        assert abs(D_int1) < 1e-13 and abs(D_mid) < 1e-13, "Interior of I_+ must be exactly cancelled to 0!"
        dD_exact = 2.0 * D_edge  # antisymmetric on I_- -> total spread is 2 * D_edge = 4*lam*dw*eta^2/alpha
        dD_formula = 4.0 * lam_t1 * dw * (eta ** 2) / alpha_t1
        assert abs(dD_exact - dD_formula) < 1e-13
        assert dD_exact <= quad_const * (t ** 2) + 1e-15
        ratio_32 = dD_exact / (t ** 1.5)
        assert ratio_32 < prev_ratio_32
        prev_ratio_32 = ratio_32
        print(f"      t={t:.0e}: eta={eta:.3e}, Delta D={dD_exact:.3e} <= {quad_const:.1f}*t^2 | "
              f"Delta D / t^(3/2) = {ratio_32:.4f} -> 0")
    assert prev_ratio_32 < 0.5  # strictly o(t^{3/2}) = o(eps0)!

    # --- 2C. Part (b2): Primary Airtight Barrier — Periodic Riesz Kernel G_s on Circle T ---
    print("  [Part (b2)] Periodic Riesz Kernel G_s on Circle T (100% Airtight across gamma in (0, 1]):")
    K_t = 96
    x_t = (np.arange(K_t) + 0.5) / K_t
    pi_t = np.ones(K_t) / K_t
    s_t = np.where(x_t < 0.5, 1.0, -1.0)
    diff_t = np.abs(x_t[:, None] - x_t[None, :])

    for gamma in [1.0, 0.75, 0.5, 0.25, 0.1]:
        C = riesz_closed_form_constants(gamma, gamma0=0.25)
        # Verify Ewald evaluation against exact zeta formula
        g_chk = eval_Gs_exact([0.0, 0.5], gamma)
        assert abs(g_chk[0] - C["G0"]) < 1e-11
        assert abs(g_chk[1] - C["G_half"]) < 1e-10
        # Verify strict concavity G_s''(z) = -A_gamma * sum |z+m|^{gamma-2} < 0 at z=0.2
        if gamma < 1.0:
            z0, h = 0.2, 1e-4
            gv = eval_Gs_exact([z0 - h, z0, z0 + h], gamma)
            g2_num = (gv[0] - 2.0 * gv[1] + gv[2]) / (h * h)
            M_h = 1500
            hurw = sum(abs(z0 + m) ** (gamma - 2.0) for m in range(-M_h, M_h + 1)) + 2.0 * ((M_h + 0.5) ** (gamma - 1.0)) / (1.0 - gamma)
            g2_form = -C["A_gam"] * hurw
            assert abs(g2_form - g2_num) / abs(g2_num) < 1e-5
            assert g2_num < 0.0
            # Verify Getoor torsion constant kappa_s at x = 0 (expm1/log1p avoids cancellation near y=0)
            s_val = C["s"]
            j1, _ = quad(lambda y: (-math.expm1(s_val * math.log1p(-y * y))) / (y ** (1.0 + 2.0 * s_val)), 0.0, 1.0)
            lap0 = 2.0 * C["c_s"] * (j1 + 1.0 / (2.0 * s_val))
            assert abs(1.0 / lap0 - C["kappa_s"]) < 1e-8

        # Build W_{s,t}^T and verify bounds in [0, 1], eps0 <= C_eps0 * t^{(2+gamma)/(1+gamma)}, and LP Delta D >= LB!
        Gmat = eval_Gs_exact(diff_t.ravel(), gamma).reshape(K_t, K_t)
        Gmat -= Gmat.mean(axis=1, keepdims=True)
        # Check all non-zero circulant Fourier eigenvalues are strictly negative!
        ev_G = np.fft.rfft(Gmat[0]).real / K_t
        assert ev_G[1:].max() < 0.0, f"Non-zero eigenvalue not negative at gamma={gamma}: {ev_G[1:].max()}"
        t_test = min(0.01, 0.8 * C["t_cap"])
        W_r = 0.5 + C["lam"] * Gmat + t_test * (s_t[:, None] + s_t[None, :])
        assert W_r.min() >= 0.0 and W_r.max() <= 1.0
        gq_r, _ = graphon_box_qp_g(W_r, pi_t, 0.25, rng, n_rand=3)
        e0_obs = gq_r / 0.5 - 1.0
        e0_ub = C["C_eps0"] * (t_test ** ((2.0 + gamma) / (1.0 + gamma)))
        assert e0_obs <= e0_ub + 1e-9, f"Riesz eps0 bound violated at gamma={gamma}: {e0_obs} > {e0_ub}"

        # Exact LP check at alpha = 0.50 across symmetric gaps
        alpha = 0.50
        best_dD = 1e9
        for g in range(0, K_t // 6):
            S = list(range(g, K_t // 2 - g)) + list(range(K_t // 2 + g, K_t - g))
            dD, _ = min_spread_lp_on_support(W_r, pi_t, S, alpha)
            if dD is not None and dD < best_dD:
                best_dD = dD
        dD_lb = C["c_LB"] * (alpha ** C["alpha_exp"]) * t_test
        if gamma < 1.0:
            assert best_dD >= dD_lb, f"Riesz Delta D LB violated at gamma={gamma}: {best_dD} < {dD_lb}"
            lb_str = f"dD_LP={best_dD:.6f} >= thm_LB={dD_lb:.2e}"
        else:
            # At gamma=1 on discrete K=96 allow O(1/K) midpoint shift <= 4*lam*(G_half-G0)/K
            disc_tol = 4.0 * C["lam"] * (C["G_half"] - C["G0"]) / K_t
            assert best_dD >= dD_lb - disc_tol
            lb_str = f"dD_LP={best_dD:.6f} >= cont_LB-O(1/K)={dD_lb:.2e}-{disc_tol:.2e}"
        print(f"    gamma={gamma:.2f} (exp={(1+gamma)/(2+gamma):.4f}): lam={C['lam']:.4f}, t={t_test:.4f}, "
              f"W in [{W_r.min():.3f},{W_r.max():.3f}] | e0_obs={e0_obs:.6f} <= ub={e0_ub:.6f} | "
              f"{lb_str} (dD/t={best_dD/t_test:.3f})")


# =============================================================================
# SUITE 3: Theorem 4(c) (Finite-Graph Transfer via Cell-Averaged W-Random Graphs)
# =============================================================================

def certify_theorem4_c(rng):
    print("\n" + "=" * 78)
    print("SUITE 3: THEOREM 4(c) (FINITE-GRAPH TRANSFER VIA CELL-AVERAGED G_n)")
    print("=" * 78)

    # Test BOTH W_{abs,t} (gamma = 1, interval) and W_{s,t}^T (gamma = 0.5, circle T) on even n = 400
    n = 400
    alpha = 0.50
    gamma0 = 0.25

    for label, kind in [("W_{abs,t} (gamma=1, [0,1])", "interval_1"), ("W_{s,t}^T (gamma=0.5, T)", "riesz_05")]:
        # Build exact cell-averaged probability matrix P (zero diagonal) on n even cells
        edges = np.linspace(0.0, 1.0, n + 1)
        x_mid = 0.5 * (edges[:-1] + edges[1:])
        if kind == "interval_1":
            lam, t = 0.35, 0.02
            s_vec = np.where(x_mid > 0.5, 1.0, -1.0)
            h_c = 1.0 / n
            D_c = np.abs(x_mid[:, None] - x_mid[None, :])
            np.fill_diagonal(D_c, h_c / 3.0)
            q_c = x_mid ** 2 - x_mid + (h_c ** 2) / 12.0
            Kr = D_c - q_c[:, None] - q_c[None, :] - 2.0 / 3.0
            W_cell = 0.5 + lam * Kr + t * (s_vec[:, None] + s_vec[None, :])
            e0_cont = (16.0 / 3.0) * math.sqrt(2.0 * (1.0 - gamma0) / lam) * (t ** 1.5)
            dD_cont_lb = 2.0 * alpha * t
        else:
            C = riesz_closed_form_constants(0.5, gamma0=gamma0)
            lam, t = C["lam"], 0.02
            s_vec = np.where(x_mid < 0.5, 1.0, -1.0)
            diff = np.abs(x_mid[:, None] - x_mid[None, :])
            Gmat = eval_Gs_exact(diff.ravel(), 0.5).reshape(n, n)
            Gmat -= Gmat.mean(axis=1, keepdims=True)
            W_cell = 0.5 + lam * Gmat + t * (s_vec[:, None] + s_vec[None, :])
            e0_cont = C["C_eps0"] * (t ** (2.5 / 1.5))
            dD_cont_lb = C["c_LB"] * (alpha ** C["alpha_exp"]) * t

        assert W_cell.min() >= 0.0 and W_cell.max() <= 1.0
        P = W_cell.copy()
        np.fill_diagonal(P, 0.0)

        # Sample simple graph G_n ~ W-random(P)
        U_rand = rng.random((n, n))
        A = np.triu((U_rand < P).astype(np.int8), 1)
        A = A + A.T

        # 3A. Verify exact cell-averaged expected edge bound on 100 random subsets S
        for _ in range(100):
            k = int(rng.integers(n // 4, n))
            S = rng.choice(n, size=k, replace=False)
            e_P = float(P[np.ix_(S, S)].sum())
            wSw = float(W_cell[np.ix_(S, S)].sum())
            assert wSw - k - 1e-9 <= e_P <= wSw + 1e-9

        # 3B. Verify cut-norm concentration |e_{G_n}(U, S) - e_P(U, S)| <= 3 * n^{3/2} on 400 random + adversarial pairs
        E_mat = A.astype(float) - P
        max_cut = 0.0
        for _ in range(400):
            U_m = rng.random(n) < rng.uniform(0.1, 0.9)
            S_m = rng.random(n) < rng.uniform(0.1, 0.9)
            val = abs(float(E_mat[np.ix_(U_m, S_m)].sum()))
            max_cut = max(max_cut, val)
        # Spectral adversarial check via top singular vector signs
        u_sv, _, vt_sv = np.linalg.svd(E_mat, full_matrices=False)
        for sgn_u in [u_sv[:, 0] >= 0, u_sv[:, 0] < 0]:
            for sgn_v in [vt_sv[0, :] >= 0, vt_sv[0, :] < 0]:
                max_cut = max(max_cut, abs(float(E_mat[np.ix_(sgn_u, sgn_v)].sum())))
        cut_bound = 3.0 * (n ** 1.5)
        assert max_cut <= cut_bound, f"Cut-norm concentration exceeded 3 n^(3/2): {max_cut} > {cut_bound}"

        # 3C. Empirical global density & one-sided density cap check
        p_obs = float(A.sum() / (n * (n - 1)))
        assert abs(p_obs - 0.5) < 2.0 / math.sqrt(n)
        w_cap, val_cap = solve_box_qp(A.astype(float), gamma0 * n, rng, n_restarts=4)
        top_idx = np.argsort(-w_cap)[:int(gamma0 * n)]
        d_top = float(A[np.ix_(top_idx, top_idx)].sum() / (len(top_idx) * (len(top_idx) - 1)))
        e0_emp = d_top / p_obs - 1.0
        assert e0_emp <= e0_cont + 8.0 / (gamma0 * math.sqrt(n))

        # 3D. Empirical degree-spread check on candidate regular induced subgraphs of size >= alpha * n
        # Test Box-QP rounded, middle-degree slice, and gapped intervals
        min_emp_spread = float("inf")
        k_req = int(alpha * n)
        cands = [
            np.arange(n // 4, n // 4 + k_req),
            np.argsort(A.sum(axis=1))[n // 4:n // 4 + k_req],
            np.concatenate([np.arange(0, k_req // 2), np.arange(n - k_req // 2, n)]),
            np.concatenate([np.arange(n // 2 - k_req // 2 - 16, n // 2 - 16), np.arange(n // 2 + 16, n // 2 + 16 + k_req // 2)]),
        ]
        for S in cands:
            sub = A[np.ix_(S, S)]
            degs = sub.sum(axis=1)
            sp = float((degs.max() - degs.min()) / max(1, degs.min()))
            min_emp_spread = min(min_emp_spread, sp)
        assert min_emp_spread > dD_cont_lb
        print(f"  [PASS] {label} (n={n}): p_obs={p_obs:.4f}, max_cut={max_cut:.1f} <= {cut_bound:.1f}, "
              f"e0_emp={e0_emp:.4f} (cont={e0_cont:.4f}), min_emp_spread={min_emp_spread:.4f} > cont_LB={dD_cont_lb:.2e}")


# =============================================================================
# SUITE 4: Proposition 5 (Two-Sided Subgraph Density Increment Oscillation Trap)
# =============================================================================

def build_oscillation_graph(L, p_plus, p_minus, exact_zero_round=False):
    """Deterministic explicit simple graph G_L on n = 4^L vertices whose nested prefix
    quarter-subsets V_0 > V_1 > ... > V_{L-1} (|V_j| = 4^{L-j}) strictly alternate p_+ <-> p_-."""
    n = 4 ** L
    # Target densities from top level j=0 (size 4^L) down to bottom level j=L-1 (size 4)
    targets = [p_plus if (j % 2 == 0) else p_minus for j in range(L)]
    A = np.zeros((n, n), dtype=np.int8)

    # Bottom level j = L-1 (size 4, 6 potential edges)
    e_prev = int(round(targets[-1] * 6.0))
    if exact_zero_round:
        assert abs(targets[-1] * 6.0 - e_prev) < 1e-12
    # Fill first e_prev pairs of K_4
    pairs_4 = [(i, k) for i in range(4) for k in range(i + 1, 4)]
    for i, k in pairs_4[:e_prev]:
        A[i, k] = A[k, i] = 1

    # Recursively expand from m = 4^{L-1-j} to 4*m = 4^{L-j}
    for j in range(L - 2, -1, -1):
        m = 4 ** (L - 1 - j)
        sz = 4 * m
        tot_pairs = sz * (sz - 1) // 2
        e_target = int(round(targets[j] * tot_pairs))
        if exact_zero_round:
            assert abs(targets[j] * tot_pairs - e_target) < 1e-12
        e_out = e_target - e_prev
        M_shell = tot_pairs - m * (m - 1) // 2
        assert 0 < e_out < M_shell, f"Shell edge count out of range at level {j}: {e_out} not in (0, {M_shell})"
        # Deterministically place exactly e_out edges in the outer shell (i, k) with k >= m, i < k
        # Fast vectorized placement: outer shell consists of upper-triangular pairs with col k in [m, sz-1], row i in [0, k-1]
        # Total pairs in column k is k; sum_{k=m}^{sz-1} k = M_shell.
        rem = e_out
        for k in range(m, sz):
            if rem <= 0:
                break
            take = min(k, rem)
            A[:take, k] = 1
            A[k, :take] = 1
            rem -= take
        assert rem == 0
        e_prev = e_target
    return A, targets


def certify_proposition5():
    print("\n" + "=" * 78)
    print("SUITE 4: PROPOSITION 5 (TWO-SIDED DENSITY INCREMENT OSCILLATION BARRIER)")
    print("=" * 78)

    # 4A. Verify infinite 4-ary fractal graphon exact densities for L=0..20
    p_plus, p_minus = 0.50, 0.44
    rho_plus = (16.0 * p_plus - p_minus) / 15.0
    rho_minus = (16.0 * p_minus - p_plus) / 15.0
    assert 0.0 < rho_minus < p_minus < p_plus < rho_plus < 1.0
    # Compute exact integral on [0, 4^{-j}]^2 via geometric series:
    # d_j = sum_{r=0}^inf (15/16) * (1/16)^r * rho_{j+r}
    for j in range(20):
        d_j = sum((15.0 / 16.0) * ((1.0 / 16.0) ** r) * (rho_plus if (j + r) % 2 == 0 else rho_minus) for r in range(60))
        expected = p_plus if j % 2 == 0 else p_minus
        assert abs(d_j - expected) < 1e-14
    print(f"  [PASS] Infinite 4-ary fractal graphon (p+={p_plus}, p-={p_minus}): "
          f"rho+={rho_plus:.6f}, rho-={rho_minus:.6f}, 20 levels exact to <1e-14")

    # 4B. Exact zero-rounding finite simple graphs G_L for (p-, p+) = (1/3, 1/2), L = 1..5 (n = 4..1024)
    for L in range(1, 6):
        A_ex, _ = build_oscillation_graph(L, 0.5, 1.0 / 3.0, exact_zero_round=True)
        assert np.array_equal(A_ex, A_ex.T) and np.all(np.diag(A_ex) == 0)
        for j in range(L):
            sz = 4 ** (L - j)
            e_j = int(A_ex[:sz, :sz].sum()) // 2
            pairs = sz * (sz - 1) // 2
            if j % 2 == 0:
                assert e_j * 2 == pairs, f"Exact 1/2 failed at L={L}, j={j}"
            else:
                assert e_j * 3 == pairs, f"Exact 1/3 failed at L={L}, j={j}"
    print("  [PASS] Exact zero-rounding simple graphs G_L (p+=1/2, p-=1/3) verified for L=1..5 (n=4..1024): 0 rounding error!")

    # 4C. Explicit n = 4^5 = 1024 simple graph witness matching (p+, p-) = (0.50, 0.44)
    A_1024, _ = build_oscillation_graph(5, 0.50, 0.44, exact_zero_round=False)
    assert np.array_equal(A_1024, A_1024.T) and np.all(np.diag(A_1024) == 0)
    traj = []
    for j in range(5):
        sz = 4 ** (5 - j)
        e_j = int(A_1024[:sz, :sz].sum()) // 2
        pairs = sz * (sz - 1) // 2
        d_j = e_j / pairs
        target_j = 0.50 if j % 2 == 0 else 0.44
        assert abs(d_j - target_j) <= 0.5 / pairs + 1e-15
        if j > 0:
            if j % 2 == 1:
                assert d_j < 0.90 * traj[-1][2], "Expected strict DOWN jump > 10%"
            else:
                assert d_j > 1.10 * traj[-1][2], "Expected strict UP jump > 10%"
        traj.append((j, sz, d_j))
    traj_str = " -> ".join(f"n={sz}: {d:.5f}" for _, sz, d in traj)
    print(f"  [PASS] Explicit simple graph G_5 (n=1024, p+=0.50, p-=0.44): {traj_str}")

    # 4D. General 4^L arithmetic feasibility certification up to L=12 (n = 16,777,216) for arbitrary eps0 in (0, 0.25)
    for eps0 in [0.20, 0.10, 0.05, 0.01]:
        p_hi = 0.50
        p_lo = 0.50 * (1.0 - 2.0 * eps0)
        k0 = 1
        while (4 ** k0) * (4 ** k0 - 1) // 2 < math.ceil(4.0 / eps0):
            k0 += 1
        for L in range(k0 + 1, k0 + 8):
            prev_e = int(round((p_hi if (L - k0) % 2 == 0 else p_lo) * (4 ** k0) * (4 ** k0 - 1) // 2))
            prev_d = prev_e / ((4 ** k0) * (4 ** k0 - 1) // 2)
            for lvl in range(k0 + 1, L + 1):
                sz = 4 ** lvl
                pairs = sz * (sz - 1) // 2
                m = sz // 4
                M_shell = pairs - m * (m - 1) // 2
                is_hi = ((L - lvl) % 2 == 0)
                tgt = p_hi if is_hi else p_lo
                e_cur = int(round(tgt * pairs))
                e_out = e_cur - prev_e
                assert 0 < e_out < M_shell
                d_cur = e_cur / pairs
                # Going downward from lvl to lvl-1 (prev_d is the quarter-subset density!)
                if is_hi:
                    assert prev_d < (1.0 - eps0) * d_cur
                else:
                    assert prev_d > (1.0 + eps0) * d_cur
                prev_e, prev_d = e_cur, d_cur
    print("  [PASS] General 4^L arbitrary-eps0 in {0.20, 0.10, 0.05, 0.01} strict alternation certified (0 violations)!")


def main():
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261219)
    certify_theorem3(rng)
    certify_theorem4_ab(rng)
    certify_theorem4_c(rng)
    certify_proposition5()
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 4 CERTIFICATION SUITES PASSED WITH 0 VIOLATIONS in {elapsed:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
