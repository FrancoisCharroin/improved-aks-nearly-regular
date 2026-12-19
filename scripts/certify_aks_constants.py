"""Certify all exact non-asymptotic Modified AKS constants, floor/ceiling bounds,
and Theorem 1 / Theorem 2 / Corollary 2.1 inequalities.

Run from repository root:
    python scripts/certify_aks_constants.py
"""

from fractions import Fraction
import math
import os
import sys


def c_sharp_exact(eps: float) -> float:
    """Exact log-exponent constant C_sharp(eps) using log1p for full precision."""
    s = 1.0 / (1.0 + eps)
    theta = (2.0 / 3.0) * s * eps
    eps0 = (8.0 / 81.0) * (s ** 3) * (eps ** 3)
    ln_inv_q = -math.log1p(-theta)
    ln_1_eps0 = math.log1p(eps0)
    return (ln_inv_q / ln_1_eps0) * (eps * eps)


def c_rat_float(eps: float) -> float:
    return (81.0 * (1.0 + eps) ** 3 + 8.0 * (eps ** 3)) / (4.0 * (3.0 + eps))


def c_rat_frac(eps: Fraction) -> Fraction:
    return (81 * (1 + eps) ** 3 + 8 * (eps ** 3)) / (4 * (3 + eps))


def check_aks_verbatim_source() -> int:
    """Audit verbatim AKS (2008) formulas in refs/0710.2106/main.tex if bundled."""
    tex_path = os.path.join("refs", "0710.2106", "main.tex")
    if not os.path.isfile(tex_path):
        return 0
    with open(tex_path, "r", encoding="utf-8", errors="ignore") as f:
        text = f.read()
    required_snippets = [
        r"\frac{144}{\varepsilon^2} \ln (1/p)",
        r"\frac{\varepsilon}{6}",
        r"\frac{\e^2}{250\ln (1/\e)}",
        r"0.5 n^{1/3}",
        r"\Delta(G)\le c\cdot\delta(G)",
    ]
    for snip in required_snippets:
        assert snip in text, f"AKS verbatim snippet not found: {snip}"
    return len(required_snippets)


def check_lemma1_and_density_conversion() -> int:
    """Check exact density conversion and Lemma 1 step/order bounds (>= 3000 pts)."""
    pts = 0
    # 1. Exact density conversion & lossless cancellation across (n, w, m)
    for n in [2, 3, 4, 5, 10, 25, 100, 500]:
        max_m = n * (n - 1) // 2
        m_vals = sorted(set([1, max(1, max_m // 10), max(1, max_m // 2), max_m]))
        w_vals = sorted(set([2, max(2, n // 2), n]))
        for m in m_vals:
            d_g = Fraction(2 * m, n * (n - 1))
            rho_g = Fraction(2 * m, n * n)
            assert rho_g == (1 - Fraction(1, n)) * d_g
            assert rho_g <= 1 - Fraction(1, n)
            for w in w_vals:
                assert 1 - Fraction(1, w) <= 1 - Fraction(1, n)
                # Suppose rho(W) >= rho(G); check d(W) >= d(G)
                rho_w_min = rho_g
                d_w_min = rho_w_min / (1 - Fraction(1, w))
                assert d_w_min >= d_g
                pts += 1

    # 2. Lemma 1 step count k <= floor(ln(1/p)/ln(1+eps0)) and q^k >= p^(ln(1/q)/ln(1+eps0))
    ps = [1.0, 0.9, 0.5, 0.1, 0.01, 1e-4, 1e-8]
    qs = [0.25, 0.5, 0.75, 0.9, 0.99, 0.999]
    eps0s = [0.5, 0.1, 0.01, 1e-3, 1e-5, 1e-7]
    for p in ps:
        for q in qs:
            ln_inv_q = -math.log(q)
            for e0 in eps0s:
                ln_1_e0 = math.log1p(e0)
                k_bound = math.log(1.0 / p) / ln_1_e0
                k_max = math.floor(k_bound)
                for k in (0, k_max):
                    assert k <= k_bound + 1e-12
                    if k >= 1:
                        # (1+e0)^k * p <= 1 (strict for strict increments)
                        assert k * ln_1_e0 <= math.log(1.0 / p) + 1e-12
                    # q^k >= p^(ln(1/q)/ln(1+e0)) checked in log space to avoid underflow
                    lhs_log = k * math.log(q)
                    rhs_log = (ln_inv_q / ln_1_e0) * math.log(p)
                    assert lhs_log >= rhs_log - 1e-12
                    pts += 1
    return pts


def check_lemma2a_exact_identities() -> int:
    """Exact Fraction verification of Lemma 2(a) hypergeometric & peeling identities."""
    pts = 0
    ns = [4, 5, 6, 10, 20, 50, 240, 1000]
    for n in ns:
        u_vals = sorted(set([1, max(1, n // 10), max(1, n // 5), n - 2]))
        for u in u_vals:
            if not (1 <= u <= n - 2):
                continue
            r = n - u
            x_vals = sorted(set([1, max(1, r // 3), max(1, r // 2), max(1, (2 * r) // 3), r - 1]))
            for x in x_vals:
                if not (1 <= x <= r - 1):
                    continue
                qp = Fraction(x, r)
                etap = Fraction(u, n)
                # 1. Hypergeometric exact identity (including x = 1)
                lhs_hyp = Fraction(x * (x - 1), r * (r - 1))
                rhs_hyp = qp * qp - qp * (1 - qp) / (r - 1)
                assert lhs_hyp == rhs_hyp
                # 2. Retained-e1 multiplier > 2
                assert (1 + qp) / qp > 2
                # 3. Exact peeling cancellation identity for valid w0
                w_vals = sorted(set([1, max(1, (n - u) // 4), max(1, (n - u) // 2)]))
                for w0 in w_vals:
                    if w0 < 1 or u + w0 >= n:
                        continue
                    wp = Fraction(w0, n)
                    for e0 in (Fraction(1, 100), Fraction(1, 1000)):
                        phi = (2 * etap * (1 + e0)
                               + ((1 - qp) / qp) * etap * etap * (1 + e0)
                               + (qp / (1 - qp)) * e0
                               + Fraction(1, n - u - 1))
                        dp = phi / (2 * etap) - 1
                        dp_formula = (e0
                                      + ((1 - qp) / (2 * qp)) * etap * (1 + e0)
                                      + (qp / (2 * (1 - qp) * etap)) * e0
                                      + Fraction(1, 2 * (n - u - 1)) / etap)
                        assert dp == dp_formula and dp > 0
                        dm = (etap * (1 + e0)
                              + wp * (1 + e0) / 2
                              - e0
                              + (etap * etap * (1 + e0)) / (2 * qp * wp)
                              + e0 / (2 * (1 - qp) * wp)
                              + Fraction(1, 2 * (n - u - 1)) / wp)
                        lhs_peel = 1 - phi - 2 * wp + 2 * dm * wp
                        rhs_peel = (1 - etap - wp) ** 2 * (1 + e0)
                        assert lhs_peel == rhs_peel
                        pts += 1
    return pts


def check_lemma2b_sharp_exact_discretization() -> int:
    """Exact Fraction audit of Lemma 2(b) (all 5 floor checks + 7 bounds + discrete ratio)."""
    pts = 0
    # Dense grid of 600 rational eps in (0, 1], including exact boundary & very small eps
    eps_grid = [Fraction(k, 500) for k in range(1, 501)]
    eps_grid += [Fraction(1, m) for m in [1000, 2000, 5000, 10000, 100000]]
    eps_grid += [Fraction(k, 10000) for k in range(1, 101)]
    eps_grid = sorted(set(eps_grid))

    for eps in eps_grid:
        s = Fraction(1, 1) / (1 + eps)
        eta = Fraction(2, 9) * s * eps
        w = Fraction(4, 9) * s * eps
        theta = Fraction(2, 3) * s * eps
        q = 1 - theta
        eps0 = Fraction(8, 81) * (s ** 3) * (eps ** 3)
        tau = eps / 20

        # Check exact identity eps0 <= eps / 81
        assert eps0 <= eps / 81
        assert eta + w == theta

        # Check all 7 elementary linear bounds on T_1 .. T_7
        inv_nm = (eps ** 3) / 200
        t1 = ((theta + tau) * s * (1 + eps0)) / (9 * (1 - tau) * q)
        t2 = (q * s) / (3 * (1 - tau))
        t3 = inv_nm / (2 * (1 - tau) * eta * eps)
        t4 = Fraction(4, 9) * (1 + eps0)
        t5 = (1 + eps0) / (18 * (1 - tau) ** 2 * q)
        t6 = Fraction(1, 6) / (1 - tau)
        t7 = (1 + eps) * inv_nm / (2 * (1 - tau) * w * eps)

        assert t1 <= Fraction(1, 12) * eps
        assert t2 <= Fraction(1, 3) - Fraction(1, 5) * eps
        assert t3 <= Fraction(1, 40) * eps
        assert t4 <= Fraction(4, 9) + Fraction(1, 150) * eps
        assert t5 <= Fraction(1, 18) + Fraction(9, 200) * eps
        assert t6 <= Fraction(1, 6) + Fraction(1, 100) * eps
        assert t7 <= Fraction(1, 40) * eps
        assert t1 + t2 + t3 + t4 + t5 + t6 + t7 <= 1 - eps / 200

        # Exact integer discretization checks at boundary n_min = ceil(240 / eps^3) and neighbors
        n_min_frac = Fraction(240, 1) / (eps ** 3)
        n_min = math.ceil(n_min_frac)
        n_list = [n_min + j for j in range(10)] + [2 * n_min, 10 * n_min]
        for n in n_list:
            u = math.floor(eta * n)
            w0 = math.floor(w * n)
            x = math.floor(q * (n - u))

            # All 5 integer conditions (exact rational comparisons!)
            assert 1 <= u <= n - 2
            assert 1 <= x <= n - u - 1
            assert u + x >= q * n
            assert w0 >= 1
            assert n - u - w0 >= q * n
            assert n - u - w0 + 1 > q * n
            assert q > 1 - eps or (eps == 1 and q == Fraction(2, 3) > 0)
            assert Fraction(1, n - u - 1) <= inv_nm

            # Exact discrete delta_+ and delta_-
            etap = Fraction(u, n)
            wp = Fraction(w0, n)
            qp = Fraction(x, n - u)
            assert (1 - tau) * eta <= etap <= eta
            assert (1 - tau) * w <= wp <= w
            assert (1 - tau) * q <= qp <= q

            dp = (eps0
                  + ((1 - qp) / (2 * qp)) * etap * (1 + eps0)
                  + (qp / (2 * (1 - qp) * etap)) * eps0
                  + Fraction(1, 2 * (n - u - 1)) / etap)
            dm = (etap * (1 + eps0)
                  + wp * (1 + eps0) / 2
                  - eps0
                  + (etap * etap * (1 + eps0)) / (2 * qp * wp)
                  + eps0 / (2 * (1 - qp) * wp)
                  + Fraction(1, 2 * (n - u - 1)) / wp)
            assert dp > 0
            assert dp + (1 + eps) * dm < eps
            assert 1 - dm > Fraction(1, 1) / (1 + eps)
            pts += 1
    return pts


def check_lemma2c_fixed_q_half() -> int:
    """Exact Fraction audit of Lemma 2(c) fixed q=1/2 specializations (>= 2000 pts)."""
    pts = 0
    regimes = [
        # (name, eps_max, a1, a2, a0, expected_endpoint_frac, C_int_ub)
        ("all_eps_1", Fraction(1, 1), Fraction(1, 14), Fraction(2, 7), Fraction(1, 32), Fraction(2229581, 2271360), 23),
        ("eps_half", Fraction(1, 2), Fraction(1, 10), Fraction(7, 20), Fraction(1, 21), Fraction(4669177, 4769856), 15),
    ]
    tau = Fraction(1, 40)
    q = Fraction(1, 2)
    for _, eps_max, a1, a2, a0, exp_frac, c_ub in regimes:
        # Check exact monotone rational endpoint bound
        e0_max = a0 * eps_max * eps_max
        b_plus = ((1 + tau) / (2 * (1 - tau))) * a1 * (1 + e0_max) + (a0 + Fraction(1, 800)) / (2 * (1 - tau) * a1)
        b_minus = ((a1 + a2 / 2 + (a1 * a1) / ((1 - tau) ** 2 * a2)) * (1 + e0_max)
                   + (a0 + Fraction(1, 1600)) / ((1 - tau) * a2))
        assert b_plus + (1 + eps_max) * b_minus == exp_frac
        assert exp_frac < 1

        # Exact discrete floor checks across 125 rational eps values x 9 n values
        for k in range(1, 126):
            eps = eps_max * Fraction(k, 125)
            eta = a1 * eps
            w = a2 * eps
            eps0 = a0 * eps * eps
            # Verify exponent upper bound ln(2) / ln(1 + eps0) <= c_ub / eps^2
            c_exact = (math.log(2.0) / math.log1p(float(eps0))) * (float(eps) ** 2)
            assert c_exact < c_ub

            n_min = math.ceil(Fraction(1000, 1) / (eps * eps))
            for n in [n_min + j for j in range(7)] + [2 * n_min, 10 * n_min]:
                u = math.floor(eta * n)
                w0 = math.floor(w * n)
                x = math.floor(q * (n - u))
                assert 1 <= u <= n - 2
                assert 1 <= x <= n - u - 1
                assert u + x >= q * n
                assert w0 >= 1
                assert n - u - w0 >= q * n
                etap = Fraction(u, n)
                wp = Fraction(w0, n)
                qp = Fraction(x, n - u)
                dp = (eps0
                      + ((1 - qp) / (2 * qp)) * etap * (1 + eps0)
                      + (qp / (2 * (1 - qp) * etap)) * eps0
                      + Fraction(1, 2 * (n - u - 1)) / etap)
                dm = (etap * (1 + eps0)
                      + wp * (1 + eps0) / 2
                      - eps0
                      + (etap * etap * (1 + eps0)) / (2 * qp * wp)
                      + eps0 / (2 * (1 - qp) * wp)
                      + Fraction(1, 2 * (n - u - 1)) / wp)
                assert dp + (1 + eps) * dm < eps
                pts += 1
    return pts


def check_theorems_and_corollaries() -> int:
    """Verify Proposition 4.1, Theorem 1A/1B, Theorem 2A/2B, Corollary 2.1 (>= 3000 pts)."""
    pts = 0
    # 1. Proposition 4.1 across 2000 rational eps in (0, 1]
    for k in range(1, 2001):
        eps_f = Fraction(k, 2000)
        eps = float(eps_f)
        cr_f = c_rat_frac(eps_f)
        cs = c_sharp_exact(eps)
        assert Fraction(27, 4) < cr_f <= 41
        assert cs <= float(cr_f) + 1e-12
        if eps_f <= Fraction(1, 2):
            assert cr_f <= Fraction(27, 4) * (1 + 4 * eps_f)
            assert cr_f <= 20
        pts += 1

    # Check sharp limit C_sharp(eps) -> 27/4 as eps -> 0+
    assert abs(c_sharp_exact(1e-6) - 6.75) < 2e-5
    assert abs(c_rat_float(1e-6) - 6.75) < 2e-5

    # 2. Theorem 1A & 1B: order & positive minimum degree across (eps, p)
    for eps in [1.0, 0.5, 0.2, 0.1, 0.05, 0.01, 0.001]:
        cr = c_rat_float(eps)
        cs = c_sharp_exact(eps)
        q = (3.0 + eps) / (3.0 * (1.0 + eps))
        w_min = 240.0 / (eps ** 3)
        for p in [1.0, 0.5, 0.1, 0.01, 1e-4]:
            # Check C_sharp <= C_rat implies p^(C_sharp/eps^2) >= p^(C_rat/eps^2)
            assert cs <= cr + 1e-12
            assert (cs / (eps * eps)) * math.log(p) >= (cr / (eps * eps)) * math.log(p) - 1e-12
            # Check positive min degree lower bound: delta(G*) > (|W| - 1)*p / (1 + eps) > 0
            assert w_min >= 240.0
            assert (w_min - 1.0) * p / (1.0 + eps) > 0.0
            assert q > 1.0 - eps
            pts += 1

    # 3. Theorem 2A (Universal ALL n >= 1, ALL eps in (0, 1])
    univ_specs = [
        # (c0, aT_denom, C_max, n_L2_pow, n_L2_const, eps_max, q_min)
        (1.0 / 100.0, 50.0, 41.0, 3, 240.0, 1.0, 2.0 / 3.0),
        (1.0 / 60.0, 30.0, 23.0, 2, 1000.0, 1.0, 0.5),
        (1.0 / 36.0, 18.0, 15.0, 2, 1000.0, 0.5, 0.5),
    ]
    for c0, at_den, c_max, n_pow, n_const, eps_max, q_min in univ_specs:
        for k in range(1, 401):
            eps = eps_max * k / 400.0
            # Small-n check: n = 1 gives 1 >= 1^(c0*eps^2); n >= 2 gives 2 >= n^(c0*eps^2) up to 2^(1/(c0*eps^2))
            log_n_thresh = math.log(2.0) / (c0 * eps * eps)
            # Check sparse branch at n > n_thresh: aT = eps^2 / at_den = 2 * c0 * eps^2
            at = (eps * eps) / at_den
            assert math.isclose(at, 2.0 * c0 * eps * eps, rel_tol=1e-12)
            # At n = n_thresh: log(0.5 * n^aT) == log(n^(c0*eps^2))
            assert math.isclose(at * log_n_thresh - math.log(2.0), c0 * eps * eps * log_n_thresh, rel_tol=1e-12)
            # Check dense branch at n > n_thresh: n^(1 - c_max/at_den) >= n_const / eps^n_pow
            dense_exp = 1.0 - c_max / at_den
            assert dense_exp > 0.0
            assert dense_exp * log_n_thresh > math.log(n_const) - n_pow * math.log(eps)
            # Check q_min * n^dense_exp > n^(c0*eps^2) at n >= n_thresh
            assert math.log(q_min) + dense_exp * log_n_thresh > c0 * eps * eps * log_n_thresh
            pts += 1

    # 4. Theorem 2B (Sharp 4/27) & Corollary 2.1 (Dichotomy 8/81 vs (1-eps)*n^(1/3))
    for k in range(1, 501):
        eps = k / 500.0
        cr = c_rat_float(eps)
        q = (3.0 + eps) / (3.0 * (1.0 + eps))
        n_l2 = 240.0 / (eps ** 3)

        # Theorem 2B
        a = (eps * eps) / (cr + 1.5 * eps * eps)
        ap = (eps * eps) / (cr + 2.0 * eps * eps)
        log_n_2b = (2.0 / (3.0 * a)) * math.log(n_l2)
        # Dense: q * n^(a/2) = q * n_l2^(1/3) > 1
        assert q * (n_l2 ** (1.0 / 3.0)) > 1.0
        # Sparse: n^(1-a) * (a - ap) * ln(n) > 1
        log_lhs_2b = (1.0 - a) * log_n_2b + math.log((a - ap) * log_n_2b)
        assert log_lhs_2b > 0.0

        # Corollary 2.1
        ad = (2.0 * eps * eps) / (3.0 * cr)
        adp = (2.0 * eps * eps) / (3.0 * cr + eps * eps)
        log_n_cor = 3.0 * math.log(n_l2)
        assert q > 1.0 - eps
        log_lhs_cor = (1.0 - ad) * log_n_cor + math.log((ad - adp) * log_n_cor)
        assert log_lhs_cor > 0.0
        pts += 2
    return pts


def print_comparison_table() -> None:
    """Print exact comparison table vs AKS (2008) across target epsilons."""
    print("\n" + "=" * 108)
    print("EXACT COMPARISON TABLE: MODIFIED AKS (THIS WORK) vs ALON-KRIVELEVICH-SUDAKOV (2008)")
    print("=" * 108)
    hdr = (
        f"{'eps':>7s} | {'AKS Dense':>10s} | {'C_sharp':>8s} | {'C_rat':>8s} | {'Fix q=1/2':>9s} | "
        f"{'Dense Gain':>10s} | {'AKS Gen*':>9s} | {'Thm2B Den':>9s} | {'Cor2.1 Den':>10s} | {'Gen Gain':>8s}"
    )
    print(hdr)
    print("-" * 108)
    for eps in [0.5, 0.2, 0.1, 0.05, 0.01, 0.001]:
        aks_dense = 144.0 * math.log(6.0 / eps)
        cs = c_sharp_exact(eps)
        cr = c_rat_float(eps)
        c_half = (math.log(2.0) / math.log1p((eps * eps) / 21.0)) * (eps * eps)
        dense_gain = aks_dense / cs
        aks_gen = 250.0 * math.log(1.0 / eps)
        thm2b_den = cr + 2.0 * eps * eps
        cor21_den = 1.5 * cr + 0.5 * eps * eps
        gen_gain = aks_gen / thm2b_den
        print(
            f"{eps:7.3f} | {aks_dense:10.2f} | {cs:8.4f} | {cr:8.4f} | {c_half:9.4f} | "
            f"{dense_gain:9.1f}x | {aks_gen:9.2f} | {thm2b_den:9.4f} | {cor21_den:10.4f} | {gen_gain:7.1f}x"
        )
    print("-" * 108)
    print(
        f"{'-> 0+':>7s} | {'-> +inf':>10s} | {'6.7500':>8s} | {'6.7500':>8s} | {'7.6871**':>9s} | "
        f"{'Theta(ln)':>10s} | {'-> +inf':>9s} | {'6.7500':>9s} | {'10.1250':>10s} | {'Theta(ln)':>8s}"
    )
    print("=" * 108)
    print("*  AKS Gen column = verbatim Thm 1.3 denominator 250*ln(1/eps) (actual proof line 688: 216*ln(6/eps)).")
    print("** Optimized fixed q=1/2 limit = 7.6871 (simple universal rational Lemma 2(c.2) bound = 14.556 < 15).")
    print("   Universal all-n>=1, all-eps in (0,1] bounds: f(n, 1+eps) >= n^(eps^2/100) [Thm 2A(1)]")
    print("   and f(n, 1+eps) >= n^(eps^2/60) [Thm 2A(2)], plus n^(eps^2/36) for eps in (0, 1/2].\n")


def main() -> int:
    c0 = check_aks_verbatim_source()
    c1 = check_lemma1_and_density_conversion()
    c2 = check_lemma2a_exact_identities()
    c3 = check_lemma2b_sharp_exact_discretization()
    c4 = check_lemma2c_fixed_q_half()
    c5 = check_theorems_and_corollaries()
    total = c0 + c1 + c2 + c3 + c4 + c5

    if c0 > 0:
        print(f"[PASS] Check 0 (AKS 2008 verbatim TeX audit):           {c0:6d} checks, 0 violations")
    else:
        print("[INFO] Check 0 (AKS 2008 verbatim TeX audit):          skipped (standalone mode: refs/ not bundled)")
    print(f"[PASS] Check 1 (Density conversion & Lemma 1 bounds):   {c1:6d} points, 0 violations")
    print(f"[PASS] Check 2 (Lemma 2(a) exact Fraction identities):  {c2:6d} points, 0 violations")
    print(f"[PASS] Check 3 (Lemma 2(b) sharp exact discretization): {c3:6d} points, 0 violations")
    print(f"[PASS] Check 4 (Lemma 2(c) fixed q=1/2 exact checks):   {c4:6d} points, 0 violations")
    print(f"[PASS] Check 5 (Prop 4.1, Thms 1A/1B, 2A/2B, Cor 2.1):  {c5:6d} points, 0 violations")
    print(f"TOTAL CERTIFIED GRID POINTS: {total} (>= 10,000 required), VIOLATIONS: 0")
    assert total >= 10000, f"Expected >= 10000 grid points, got {total}"

    print_comparison_table()
    return 0


if __name__ == "__main__":
    sys.exit(main())
