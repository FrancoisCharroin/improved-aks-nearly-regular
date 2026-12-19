import ImprovedAKS.Turan
import ImprovedAKS.Regularize

/-!
# Main Theorems: Improved Dense and General AKS Bounds (Removing `ln(1/ε)`)

Complete, end-to-end deterministic formalization matching the companion manuscript verbatim:
- **Proposition 4.1:** Exact properties of `C_sharp` and `C_rat` (`C_sharp ≤ C_rat`,
  `C_rat → 27/4`, `C_rat ≤ (27/4)*(1 + 4*ε) ≤ 20` on `(0, 1/2]`, `C_rat ≤ 41` on `(0, 1]`).
- **Theorem 1A (`theorem1a_dense_sharp`):** Dense graphs (`d(G) ≥ p`) with sharp `27/4`
  limiting exponent `C_rat(ε)/ε^2` and certified positive minimum degree `δ(G[S*]) ≥ 1`.
- **Theorem 1B (`theorem1b_dense_universal_half`, `theorem1b_dense_universal_one`):**
  Clean universal dense bounds with NO `ln(1/ε)` factor (`p^(20/ε^2) * n` on `(0, 1/2]`,
  `p^(41/ε^2) * n` on `(0, 1]`).
- **Theorem 2A (`theorem2a_general_universal`):** Universal all-`n ≥ 1`, all-`ε ∈ (0, 1]`
  bound `f(n, 1 + ε) ≥ n^(ε^2 / 100)`.
- **Theorem 2B (`theorem2b_general_sharp`):** Sharp `4/27` general AKS bound
  `f(n, 1 + ε) ≥ n^(ε^2 / (C_rat(ε) + 2*ε^2))` for all explicit `n ≥ n₀(ε)`.
- **Corollary 2.1 (`corollary2_1_dichotomy`):** Sharp `8/81` vs `(1 - ε) * n^(1/3)` dichotomy.
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

section ExponentBounds

/-- Exact log-exponent constant of Lemma 1 + Lemma 2(b). -/
noncomputable def C_sharp (ε : ℝ) : ℝ :=
  Real.log (1 / qParam ε) / Real.log (1 + eps0Param ε) * ε ^ 2

/-- Elementary log-free rational upper bound on `C_sharp(ε)`, with `lim_{ε→0⁺} C_rat(ε) = 27/4`. -/
noncomputable def C_rat (ε : ℝ) : ℝ :=
  (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) / (4 * (3 + ε))

lemma C_rat_zero : C_rat 0 = 27 / 4 := by
  unfold C_rat; norm_num

lemma C_rat_gt_27_4 {ε : ℝ} (hε0 : 0 < ε) : 27 / 4 < C_rat ε := by
  unfold C_rat
  have hden : 0 < 4 * (3 + ε) := by linarith only [hε0]
  rw [lt_div_iff₀ hden]
  have hdiff : (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) - (27 / 4) * (4 * (3 + ε)) =
      216 * ε + 243 * ε ^ 2 + 89 * ε ^ 3 := by ring
  have hpos : 0 < 216 * ε + 243 * ε ^ 2 + 89 * ε ^ 3 := by positivity
  linarith only [hdiff, hpos]

lemma C_rat_le_41 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : C_rat ε ≤ 41 := by
  unfold C_rat
  have hden : 0 < 4 * (3 + ε) := by linarith only [hε0]
  rw [div_le_iff₀ hden]
  have hdiff : 41 * (4 * (3 + ε)) - (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) =
      411 - 79 * ε - 243 * ε ^ 2 - 89 * ε ^ 3 := by ring
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  linarith only [hdiff, hε1, hε2, hε3]

lemma C_rat_le_linear_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    C_rat ε ≤ (27 / 4) * (1 + 4 * ε) := by
  unfold C_rat
  have hden : 0 < 4 * (3 + ε) := by linarith only [hε0]
  rw [div_le_iff₀ hden]
  have hdiff : (27 / 4) * (1 + 4 * ε) * (4 * (3 + ε)) - (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) =
      ε * (108 - 135 * ε - 89 * ε ^ 2) := by ring
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε0, hε1]
  have hinner : 0 ≤ 108 - 135 * ε - 89 * ε ^ 2 := by linarith only [hε1, hε2]
  have hprod : 0 ≤ ε * (108 - 135 * ε - 89 * ε ^ 2) := mul_nonneg hε0.le hinner
  linarith only [hdiff, hprod]

lemma C_rat_le_20 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : C_rat ε ≤ 20 := by
  unfold C_rat
  have hden : 0 < 4 * (3 + ε) := by linarith only [hε0]
  rw [div_le_iff₀ hden]
  have hdiff : 20 * (4 * (3 + ε)) - (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) =
      159 - 163 * ε - 243 * ε ^ 2 - 89 * ε ^ 3 := by ring
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε0, hε1]
  have hε3 : ε ^ 3 ≤ 1 / 8 := by nlinarith only [hε0, hε1, hε2]
  linarith only [hdiff, hε1, hε2, hε3]

lemma C_sharp_le_C_rat {ε : ℝ} (hε0 : 0 < ε) : C_sharp ε ≤ C_rat ε := by
  unfold C_sharp C_rat
  have h1ε : 0 < 1 + ε := by linarith only [hε0]
  have h3ε : 0 < 3 + ε := by linarith only [hε0]
  have hq_pos : 0 < qParam ε := by unfold qParam; positivity
  have hε₀_pos : 0 < eps0Param ε := by unfold eps0Param; positivity
  have hlog_q : Real.log (1 / qParam ε) ≤ 2 * ε / (3 + ε) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hq_pos)
    have heq : 1 / qParam ε - 1 = 2 * ε / (3 + ε) := by
      unfold qParam; field_simp [h1ε.ne', h3ε.ne']; ring
    linarith only [h1, heq]
  have hlog_ε₀ : eps0Param ε / (1 + eps0Param ε) ≤ Real.log (1 + eps0Param ε) := by
    have hinv_pos : 0 < 1 / (1 + eps0Param ε) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [one_div, Real.log_inv] at h1
    have heq : (1 + eps0Param ε)⁻¹ - 1 = -(eps0Param ε / (1 + eps0Param ε)) := by
      have hne : 1 + eps0Param ε ≠ 0 := by linarith only [hε₀_pos]
      field_simp [hne]; ring
    linarith only [h1, heq]
  have hlog_ε₀_pos : 0 < Real.log (1 + eps0Param ε) := Real.log_pos (by linarith only [hε₀_pos])
  have hfrac_pos : 0 < eps0Param ε / (1 + eps0Param ε) := by positivity
  have hdiv : Real.log (1 / qParam ε) / Real.log (1 + eps0Param ε) ≤
      (2 * ε / (3 + ε)) / (eps0Param ε / (1 + eps0Param ε)) := by
    have hq_lt1 : qParam ε < 1 := by
      unfold qParam; rw [div_lt_one (by linarith only [hε0])]; linarith only [hε0]
    have hlog_q_nn : 0 ≤ Real.log (1 / qParam ε) :=
      Real.log_nonneg ((one_le_div hq_pos).mpr hq_lt1.le)
    exact div_le_div₀ (by positivity) hlog_q hfrac_pos hlog_ε₀
  have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg ε)
  have hident : (2 * ε / (3 + ε)) / (eps0Param ε / (1 + eps0Param ε)) * ε ^ 2 =
      (81 * (1 + ε) ^ 3 + 8 * ε ^ 3) / (4 * (3 + ε)) := by
    unfold eps0Param
    have hden_ne : 81 * (1 + ε) ^ 3 + 8 * ε ^ 3 ≠ 0 := by positivity
    field_simp [h1ε.ne', h3ε.ne', hε0.ne', hden_ne]
    ring
  linarith only [hmul, hident]

/-- Exact sharp limiting constant `lim_{ε→0⁺} C_rat(ε) = 27/4`. -/
lemma tendsto_C_rat_27_4 :
    Filter.Tendsto C_rat (nhdsWithin 0 (Set.Ioi 0)) (nhds (27 / 4)) := by
  have hcont : ContinuousAt C_rat 0 := by
    unfold C_rat
    fun_prop (disch := norm_num)
  rw [← C_rat_zero]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end ExponentBounds

section ElementaryExpHelpers

/-- Elementary bound `e < 2.8` from `1 - 1/20 ≤ exp(-1/20)` raised to the 20th power. -/
private lemma exp_one_lt_28_10 : Real.exp 1 < 28 / 10 := by
  have h1 : (19 : ℝ) / 20 ≤ Real.exp (-(1 / 20 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 20 : ℝ))
    linarith only [this]
  have h2 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith only [hmul]
  have hpow : (Real.exp (1 / 20 : ℝ)) ^ 20 ≤ (20 / 19 : ℝ) ^ 20 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 20
  have hexp_eq : (Real.exp (1 / 20 : ℝ)) ^ 20 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp_eq] at hpow
  have hnum : (20 / 19 : ℝ) ^ 20 < 28 / 10 := by norm_num
  linarith only [hpow, hnum]

private lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have h1 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hsq : (Real.exp 1) ^ 2 < (28 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ exp_one_lt_28_10 (Real.exp_pos _).le (by norm_num)
    have hnum : (28 / 10 : ℝ) ^ 2 < (2 : ℝ) ^ 3 := by norm_num
    linarith only [hsq, hnum]
  have hlog := Real.log_lt_log (Real.exp_pos 2) h1
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

private lemma log_240_gt_five : (5 : ℝ) < Real.log 240 := by
  have h1 : Real.exp 5 < 240 := by
    have heq : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hpow : (Real.exp 1) ^ 5 < (28 / 10 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ exp_one_lt_28_10 (Real.exp_pos _).le (by norm_num)
    have hnum : (28 / 10 : ℝ) ^ 5 < 240 := by norm_num
    linarith only [hpow, hnum]
  have hlog := Real.log_lt_log (Real.exp_pos 5) h1
  rwa [Real.log_exp] at hlog

private lemma rpow_two_18_ge_240 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    240 / ε ^ 3 ≤ (2 : ℝ) ^ (18 / ε ^ 2) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have h1 : 12 / ε ^ 2 < Real.log 2 * (18 / ε ^ 2) := by
    have hlt := log_two_gt_two_thirds
    have hpos : 0 < 18 / ε ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    have hval : (2 : ℝ) / 3 * (18 / ε ^ 2) = 12 / ε ^ 2 := by ring
    linarith only [hmul, hval]
  have hexp_lt : Real.exp (12 / ε ^ 2) < (2 : ℝ) ^ (18 / ε ^ 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr h1
  have hstep : 1 + 1 / ε ^ 2 ≤ Real.exp (1 / ε ^ 2) := by
    have := Real.add_one_le_exp (1 / ε ^ 2)
    linarith only [this]
  have hpow : (1 + 1 / ε ^ 2) ^ 12 ≤ Real.exp (12 / ε ^ 2) := by
    have heq : (Real.exp (1 / ε ^ 2)) ^ 12 = Real.exp (12 / ε ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← heq]
    exact pow_le_pow_left₀ (by positivity) hstep 12
  have hge2 : (2 : ℝ) ≤ 1 + 1 / ε ^ 2 := by
    have : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr hε2_le1
    linarith only [this]
  have hge_inv : 1 / ε ^ 2 ≤ 1 + 1 / ε ^ 2 := by linarith
  have hsplit : (2 : ℝ) ^ 9 * (1 / ε ^ 2) ^ 3 ≤ (1 + 1 / ε ^ 2) ^ 12 := by
    have h9 : (2 : ℝ) ^ 9 ≤ (1 + 1 / ε ^ 2) ^ 9 := pow_le_pow_left₀ (by norm_num) hge2 9
    have h3 : (1 / ε ^ 2) ^ 3 ≤ (1 + 1 / ε ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hge_inv 3
    have hmul := mul_le_mul h9 h3 (by positivity) (by positivity)
    have heq : (1 + 1 / ε ^ 2) ^ 9 * (1 + 1 / ε ^ 2) ^ 3 = (1 + 1 / ε ^ 2) ^ 12 := by ring
    linarith only [hmul, heq]
  have h240 : 240 / ε ^ 3 ≤ (2 : ℝ) ^ 9 * (1 / ε ^ 2) ^ 3 := by
    have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
    have hval : (2 : ℝ) ^ 9 * (1 / ε ^ 2) ^ 3 = 512 / (ε ^ 3 * ε ^ 3) := by ring
    rw [hval, div_le_div_iff₀ hε3_pos (by positivity)]
    have h1 : 240 * (ε ^ 3 * ε ^ 3) ≤ 240 * ε ^ 3 := by
      have := mul_le_mul_of_nonneg_left hε3_le1 (by positivity : (0 : ℝ) ≤ 240 * ε ^ 3)
      linarith only [this]
    linarith only [h1, hε3_pos]
  linarith only [h240, hsplit, hpow, hexp_lt]

private lemma exp_11_ge_60 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    60 / ε ^ 2 ≤ Real.exp (11 / ε ^ 2) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hstep : 1 + 1 / ε ^ 2 ≤ Real.exp (1 / ε ^ 2) := by
    have := Real.add_one_le_exp (1 / ε ^ 2)
    linarith only [this]
  have hpow : (1 + 1 / ε ^ 2) ^ 11 ≤ Real.exp (11 / ε ^ 2) := by
    have heq : (Real.exp (1 / ε ^ 2)) ^ 11 = Real.exp (11 / ε ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← heq]
    exact pow_le_pow_left₀ (by positivity) hstep 11
  have hge2 : (2 : ℝ) ≤ 1 + 1 / ε ^ 2 := by
    have : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr hε2_le1
    linarith only [this]
  have hge_inv : 1 / ε ^ 2 ≤ 1 + 1 / ε ^ 2 := by linarith
  have hsplit : (2 : ℝ) ^ 10 * (1 / ε ^ 2) ≤ (1 + 1 / ε ^ 2) ^ 11 := by
    have h10 : (2 : ℝ) ^ 10 ≤ (1 + 1 / ε ^ 2) ^ 10 := pow_le_pow_left₀ (by norm_num) hge2 10
    have hmul := mul_le_mul h10 hge_inv (by positivity) (by positivity)
    have heq : (1 + 1 / ε ^ 2) ^ 10 * (1 + 1 / ε ^ 2) = (1 + 1 / ε ^ 2) ^ 11 := by ring
    linarith only [hmul, heq]
  have h60 : 60 / ε ^ 2 ≤ (2 : ℝ) ^ 10 * (1 / ε ^ 2) := by
    have hval : (2 : ℝ) ^ 10 * (1 / ε ^ 2) = 1024 / ε ^ 2 := by ring
    rw [hval]
    exact div_le_div_of_nonneg_right (by norm_num) hε2_pos.le
  linarith only [h60, hsplit, hpow]

end ElementaryExpHelpers

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1A (Improved Dense AKS — Sharp Non-Asymptotic Form with Constant `C_rat(ε) → 27/4`):**
For every `ε ∈ (0, 1]`, `p ∈ (0, 1]`, and finite simple graph `G` on
`n ≥ (240 / ε^3) * p^(- C_rat ε / ε^2)` vertices with `pairDensity G univ ≥ p`,
there exists an induced subset `S* ⊆ univ` such that:
1. `IsNearlyRegular G S* (1 + ε)`,
2. `|S*| > (1 - 2ε/(3(1+ε))) * p^(C_rat(ε)/ε^2) * n > (1 - ε) * p^(C_rat(ε)/ε^2) * n`,
3. `∀ v ∈ S*, ((p^(C_rat(ε)/ε^2) * n - 1) / (1 + ε)) * p < deg_{G[S*]}(v)` and `1 ≤ deg_{G[S*]}(v)`. -/
theorem theorem1a_dense_sharp (G : SimpleGraph V) {ε p : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : (240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2) ≤ (Fintype.card V : ℝ))
    (hd : p ≤ pairDensity G Finset.univ) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (1 - 2 * ε / (3 * (1 + ε))) * p ^ (C_rat ε / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (1 - ε) * p ^ (C_rat ε / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (∀ v ∈ S, ((p ^ (C_rat ε / ε ^ 2) * (Fintype.card V : ℝ) - 1) / (1 + ε)) * p <
        (degIn G S v : ℝ)) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  set n : ℕ := Fintype.card V
  have h1ε : 0 < 1 + ε := by linarith only [hε0]
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hC_pos : 0 < C_rat ε := lt_trans (by norm_num) (C_rat_gt_27_4 hε0)
  have hp_pow_pos : 0 < p ^ (C_rat ε / ε ^ 2) := Real.rpow_pos_of_pos hp0 _
  have hp_neg_ge1 : 1 ≤ p ^ (-C_rat ε / ε ^ 2) := by
    have hexp : -C_rat ε / ε ^ 2 ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hC_pos.le hε2_pos.le)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1 hexp
  have hn_ge_240 : (240 : ℝ) ≤ (n : ℝ) := by
    have h1 : (240 : ℝ) ≤ 240 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
    have h2 : (240 / ε ^ 3) * 1 ≤ (240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2) :=
      mul_le_mul_of_nonneg_left hp_neg_ge1 (by positivity)
    linarith only [h1, h2, hn]
  have hn2 : 2 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_240]
    exact_mod_cast this
  have hq0 : 0 < qParam ε := by unfold qParam; positivity
  have hq1 : qParam ε < 1 := by
    unfold qParam; rw [div_lt_one (by linarith only [hε0])]; linarith only [hε0]
  have hε₀0 : 0 < eps0Param ε := by unfold eps0Param; positivity
  -- Apply Lemma 1
  obtain ⟨W, _, k, hW2, hWE, hWd, _, _, _, hWcard_sharp, hWcap⟩ :=
    lemma1_density_increment G Finset.univ hn2 hp0 hd hq0 hq1 hε₀0
  rw [Finset.card_univ] at hWcard_sharp
  -- Convert C_sharp to C_rat (since p ≤ 1 and C_sharp ≤ C_rat)
  have hexp_le : Real.log (1 / qParam ε) / Real.log (1 + eps0Param ε) ≤ C_rat ε / ε ^ 2 := by
    have h1 := C_sharp_le_C_rat hε0
    unfold C_sharp at h1
    exact (le_div_iff₀ hε2_pos).mpr h1
  have hp_mono : p ^ (C_rat ε / ε ^ 2) ≤ p ^ (Real.log (1 / qParam ε) / Real.log (1 + eps0Param ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hexp_le
  have hWcard_rat : p ^ (C_rat ε / ε ^ 2) * (n : ℝ) ≤ (W.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hp_mono (Nat.cast_nonneg n)).trans hWcard_sharp
  have hW_ge_240 : 240 / ε ^ 3 ≤ (W.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn hp_pow_pos.le
    have hcancel : p ^ (C_rat ε / ε ^ 2) * ((240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2)) =
        240 / ε ^ 3 := by
      have : p ^ (C_rat ε / ε ^ 2) * p ^ (-C_rat ε / ε ^ 2) = 1 := by
        rw [← Real.rpow_add hp0]
        have : C_rat ε / ε ^ 2 + -C_rat ε / ε ^ 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      calc p ^ (C_rat ε / ε ^ 2) * ((240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2))
          = (240 / ε ^ 3) * (p ^ (C_rat ε / ε ^ 2) * p ^ (-C_rat ε / ε ^ 2)) := by ring
        _ = 240 / ε ^ 3 := by rw [this, mul_one]
    linarith only [hmul, hcancel, hWcard_rat]
  -- Apply Lemma 2(b) to W
  obtain ⟨S, _, hSgt_q, hSgt_1ε, hSNR, hSdeg_gt, hSdeg_pos⟩ :=
    lemma2b_regularize_sharp G W hε0 hε1 hWE hW_ge_240 hWcap
  have hq_eq : qParam ε = 1 - 2 * ε / (3 * (1 + ε)) := by
    unfold qParam; field_simp [h1ε.ne']; ring
  have hS_bound1 : (1 - 2 * ε / (3 * (1 + ε))) * p ^ (C_rat ε / ε ^ 2) * (n : ℝ) < (S.card : ℝ) := by
    have h1 : qParam ε * (p ^ (C_rat ε / ε ^ 2) * (n : ℝ)) ≤ qParam ε * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_left hWcard_rat hq0.le
    rw [hq_eq] at h1 hSgt_q
    linarith only [h1, hSgt_q]
  have hS_bound2 : (1 - ε) * p ^ (C_rat ε / ε ^ 2) * (n : ℝ) < (S.card : ℝ) := by
    have h1 : (1 - ε) * (p ^ (C_rat ε / ε ^ 2) * (n : ℝ)) ≤ (1 - ε) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_left hWcard_rat (by linarith only [hε1])
    linarith only [h1, hSgt_1ε]
  have hS_deg : ∀ v ∈ S, ((p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1) / (1 + ε)) * p <
      (degIn G S v : ℝ) := by
    intro v hv
    have hgt := hSdeg_gt v hv
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (by omega : 0 < W.card)
    have havg : (twoEdges G W : ℝ) / (W.card : ℝ) = ((W.card : ℝ) - 1) * pairDensity G W := by
      rw [twoEdges_eq_pairDensity_mul hW2]
      field_simp [hW_pos.ne']
    have havg_ge : (p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1) * p ≤ (twoEdges G W : ℝ) / (W.card : ℝ) := by
      rw [havg]
      have h1 : p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1 ≤ (W.card : ℝ) - 1 := by linarith only [hWcard_rat]
      have hW1_nn : 0 ≤ (W.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
        linarith only [this]
      exact mul_le_mul h1 hWd hp0.le hW1_nn
    have hdiv : ((p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1) * p) / (1 + ε) ≤
        ((twoEdges G W : ℝ) / (W.card : ℝ)) / (1 + ε) :=
      div_le_div_of_nonneg_right havg_ge h1ε.le
    have hrew : ((p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1) / (1 + ε)) * p =
        ((p ^ (C_rat ε / ε ^ 2) * (n : ℝ) - 1) * p) / (1 + ε) := by ring
    linarith only [hgt, hdiv, hrew]
  exact ⟨S, hSNR, hS_bound1, hS_bound2, hS_deg, hSdeg_pos⟩

/-- **Theorem 1B.1a (Dense Linear Envelope on `ε ∈ (0, 1/2]` — Sharp `27/4 * (1 + 4ε)`):**
Clean non-asymptotic dense bound with NO `ln(1/ε)` factor and sharp linear-in-`ε` envelope. -/
theorem theorem1b_dense_linear_half (G : SimpleGraph V) {ε p : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : (240 / ε ^ 3) * p ^ (-((27 / 4) * (1 + 4 * ε)) / ε ^ 2) ≤ (Fintype.card V : ℝ))
    (hd : p ≤ pairDensity G Finset.univ) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (1 - ε) * p ^ ((27 / 4) * (1 + 4 * ε) / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hC_lin : C_rat ε ≤ (27 / 4) * (1 + 4 * ε) := C_rat_le_linear_half hε0 hε1
  have hneg_mono : p ^ (-C_rat ε / ε ^ 2) ≤ p ^ (-((27 / 4) * (1 + 4 * ε)) / ε ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    exact div_le_div_of_nonneg_right (by linarith only [hC_lin]) hε2.le
  have hn' : (240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2) ≤ (Fintype.card V : ℝ) :=
    (mul_le_mul_of_nonneg_left hneg_mono (by positivity)).trans hn
  obtain ⟨S, hNR, _, hS1ε, _, hdeg⟩ :=
    theorem1a_dense_sharp G hε0 (by linarith only [hε1]) hp0 hp1 hn' hd
  have hmono1 : p ^ ((27 / 4) * (1 + 4 * ε) / ε ^ 2) ≤ p ^ (C_rat ε / ε ^ 2) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (div_le_div_of_nonneg_right hC_lin hε2.le)
  have h1ε_nn : 0 ≤ 1 - ε := by linarith only [hε1]
  have hB1 : (1 - ε) * p ^ ((27 / 4) * (1 + 4 * ε) / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono1 h1ε_nn) (Nat.cast_nonneg (Fintype.card V))
    linarith only [h1, hS1ε]
  exact ⟨S, hNR, hB1, hdeg⟩

/-- **Theorem 1B.1b (Dense Universal Constant 20 on `ε ∈ (0, 1/2]`):**
Clean universal dense bound with NO `ln(1/ε)` factor. -/
theorem theorem1b_dense_universal_half (G : SimpleGraph V) {ε p : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : (240 / ε ^ 3) * p ^ (-20 / ε ^ 2) ≤ (Fintype.card V : ℝ))
    (hd : p ≤ pairDensity G Finset.univ) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (1 - ε) * p ^ (20 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hC_20 : C_rat ε ≤ 20 := C_rat_le_20 hε0 hε1
  have hneg_mono : p ^ (-C_rat ε / ε ^ 2) ≤ p ^ (-20 / ε ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    exact div_le_div_of_nonneg_right (by linarith only [hC_20]) hε2.le
  have hn' : (240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2) ≤ (Fintype.card V : ℝ) :=
    (mul_le_mul_of_nonneg_left hneg_mono (by positivity)).trans hn
  obtain ⟨S, hNR, _, hS1ε, _, hdeg⟩ :=
    theorem1a_dense_sharp G hε0 (by linarith only [hε1]) hp0 hp1 hn' hd
  have hmono : p ^ (20 / ε ^ 2) ≤ p ^ (C_rat ε / ε ^ 2) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (div_le_div_of_nonneg_right hC_20 hε2.le)
  have h1ε_nn : 0 ≤ 1 - ε := by linarith only [hε1]
  have hB : (1 - ε) * p ^ (20 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono h1ε_nn) (Nat.cast_nonneg (Fintype.card V))
    linarith only [h1, hS1ε]
  exact ⟨S, hNR, hB, hdeg⟩

/-- **Theorem 1B.2 (Dense Universal Bound on ALL `ε ∈ (0, 1]` with Constant 41):** -/
theorem theorem1b_dense_universal_one (G : SimpleGraph V) {ε p : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : (240 / ε ^ 3) * p ^ (-41 / ε ^ 2) ≤ (Fintype.card V : ℝ))
    (hd : p ≤ pairDensity G Finset.univ) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (1 - 2 * ε / (3 * (1 + ε))) * p ^ (41 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (1 - ε) * p ^ (41 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hC41 : C_rat ε ≤ 41 := C_rat_le_41 hε0 hε1
  have hneg_mono : p ^ (-C_rat ε / ε ^ 2) ≤ p ^ (-41 / ε ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    exact div_le_div_of_nonneg_right (by linarith only [hC41]) hε2.le
  have hn' : (240 / ε ^ 3) * p ^ (-C_rat ε / ε ^ 2) ≤ (Fintype.card V : ℝ) :=
    (mul_le_mul_of_nonneg_left hneg_mono (by positivity)).trans hn
  obtain ⟨S, hNR, hSq, hS1ε, _, hdeg⟩ := theorem1a_dense_sharp G hε0 hε1 hp0 hp1 hn' hd
  have hmono : p ^ (41 / ε ^ 2) ≤ p ^ (C_rat ε / ε ^ 2) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (div_le_div_of_nonneg_right hC41 hε2.le)
  have hq_nn : 0 ≤ 1 - 2 * ε / (3 * (1 + ε)) := by
    have : 2 * ε / (3 * (1 + ε)) ≤ 1 := by
      rw [div_le_one (by linarith only [hε0])]; linarith only [hε0]
    linarith only [this]
  have hB1 : (1 - 2 * ε / (3 * (1 + ε))) * p ^ (41 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono hq_nn) (Nat.cast_nonneg (Fintype.card V))
    linarith only [h1, hSq]
  have h1ε_nn : 0 ≤ 1 - ε := by linarith only [hε1]
  have hB2 : (1 - ε) * p ^ (41 / ε ^ 2) * (Fintype.card V : ℝ) < (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono h1ε_nn) (Nat.cast_nonneg (Fintype.card V))
    linarith only [h1, hS1ε]
  exact ⟨S, hNR, hB1, hB2, hdeg⟩

/-- Every simple graph on `n ≥ 2` vertices contains a `c`-nearly regular induced subgraph
of order `≥ 2` (for any `c ≥ 1`): either `G` is edgeless (`univ`) or any edge `{u, v}` is `1`-regular. -/
lemma exists_nearlyRegular_card_ge_two (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ S : Finset V, IsNearlyRegular G S c ∧ 2 ≤ S.card := by
  by_cases hadj : ∃ u v : V, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hadj
    have hne : u ≠ v := G.ne_of_adj huv
    refine ⟨{u, v}, ?_, ?_⟩
    · intro x hx y hy
      have hdeg_u : degIn G {u, v} u = 1 := by
        unfold degIn
        have hfilt : ({u, v} : Finset V).filter (G.Adj u) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hw⟩
            · exact absurd hw (G.loopless.irrefl _)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, huv⟩
        rw [hfilt, Finset.card_singleton]
      have hdeg_v : degIn G {u, v} v = 1 := by
        unfold degIn
        have hfilt : ({u, v} : Finset V).filter (G.Adj v) = {u} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hw⟩
            · rfl
            · exact absurd hw (G.loopless.irrefl _)
          · rintro rfl
            exact ⟨Or.inl rfl, (G.adj_comm _ _).mp huv⟩
        rw [hfilt, Finset.card_singleton]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · rw [hdeg_u]; norm_num; linarith only [hc]
        · rw [Finset.mem_singleton.mp hy', hdeg_u, hdeg_v]; norm_num; linarith only [hc]
      · rw [Finset.mem_singleton.mp hx']
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · rw [hdeg_u, hdeg_v]; norm_num; linarith only [hc]
        · rw [Finset.mem_singleton.mp hy', hdeg_v]; norm_num; linarith only [hc]
    · rw [Finset.card_pair hne]
  · push Not at hadj
    refine ⟨Finset.univ, ?_, by simpa using hn⟩
    have hind : IsIndepSet G Finset.univ := fun u _ v _ => hadj u v
    exact hind.isNearlyRegular c

/-- **Theorem 2A (Improved General AKS — Universal All-`n ≥ 1`, All-`ε ∈ (0, 1]` Bound):**
For EVERY finite simple graph `G` on `n ≥ 1` vertices and EVERY `ε ∈ (0, 1]`,
`G` contains a `(1 + ε)`-nearly regular induced subgraph of order `≥ n^(ε^2 / 100)`.
Zero `ln(1/ε)` factor, zero finite-`n` threshold. -/
theorem theorem2a_general_universal (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (Fintype.card V : ℝ) ^ (ε ^ 2 / 100) ≤ (S.card : ℝ) := by
  set n : ℕ := Fintype.card V
  by_cases hn1 : n = 1
  · refine ⟨Finset.univ, isNearlyRegular_of_card_le_one (by rw [Finset.card_univ]; omega) _, ?_⟩
    rw [Finset.card_univ, show Fintype.card V = n from rfl, hn1]
    simp
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    by_cases hsmall : (n : ℝ) ≤ (2 : ℝ) ^ (100 / ε ^ 2)
    · -- Small n ≤ 2^(100/ε^2): f(n, 1+ε) ≥ 2 ≥ n^(ε^2/100)
      have hc1 : (1 : ℝ) ≤ 1 + ε := by linarith only [hε0]
      obtain ⟨S, hNR, hS2⟩ := exists_nearlyRegular_card_ge_two G hn2 hc1
      refine ⟨S, hNR, ?_⟩
      have hpow : (n : ℝ) ^ (ε ^ 2 / 100) ≤ ((2 : ℝ) ^ (100 / ε ^ 2)) ^ (ε ^ 2 / 100) :=
        Real.rpow_le_rpow hn_pos.le hsmall (by positivity)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
      have hcancel : (100 / ε ^ 2) * (ε ^ 2 / 100) = 1 := by field_simp [hε2_pos.ne']
      rw [hcancel, Real.rpow_one] at hpow
      have hS2_r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
      linarith only [hpow, hS2_r]
    · -- Large n > 2^(100/ε^2): split at p₀ = n^(-ε^2 / 50)
      push Not at hsmall
      have hn_pow_gt2 : (2 : ℝ) < (n : ℝ) ^ (ε ^ 2 / 100) := by
        have hlt : ((2 : ℝ) ^ (100 / ε ^ 2)) ^ (ε ^ 2 / 100) < (n : ℝ) ^ (ε ^ 2 / 100) :=
          Real.rpow_lt_rpow (by positivity) hsmall (by positivity)
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlt
        have hcancel : (100 / ε ^ 2) * (ε ^ 2 / 100) = 1 := by field_simp [hε2_pos.ne']
        rwa [hcancel, Real.rpow_one] at hlt
      set aT : ℝ := ε ^ 2 / 50
      set p0 : ℝ := (n : ℝ) ^ (-aT)
      have haT_pos : 0 < aT := by positivity
      have haT_lt1 : aT < 1 := by dsimp only [aT]; linarith only [hε2_le1]
      have hp0_pos : 0 < p0 := Real.rpow_pos_of_pos hn_pos _
      have hp0_le1 : p0 ≤ 1 := by
        dsimp only [p0]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn_ge2]) (by linarith only [haT_pos])
      by_cases hdense : p0 ≤ pairDensity G Finset.univ
      · -- Dense case: apply Theorem 1B.2 (C = 41)
        have hpow_calc : p0 ^ (41 / ε ^ 2) * (n : ℝ) = (n : ℝ) ^ ((9 : ℝ) / 50) := by
          dsimp only [p0, aT]
          rw [← Real.rpow_mul hn_pos.le]
          conv_rhs => rw [show ((9 : ℝ) / 50) = -(ε ^ 2 / 50) * (41 / ε ^ 2) + 1 by
            field_simp [hε2_pos.ne']; ring]
          rw [Real.rpow_add hn_pos, Real.rpow_one]
        have hn_9_50_gt : (2 : ℝ) ^ (18 / ε ^ 2) < (n : ℝ) ^ ((9 : ℝ) / 50) := by
          have hlt := Real.rpow_lt_rpow (by positivity) hsmall (by norm_num : (0 : ℝ) < 9 / 50)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlt
          have hval : (100 / ε ^ 2) * ((9 : ℝ) / 50) = 18 / ε ^ 2 := by ring
          rwa [hval] at hlt
        have h240_le : 240 / ε ^ 3 ≤ (n : ℝ) ^ ((9 : ℝ) / 50) :=
          (rpow_two_18_ge_240 hε0 hε1).trans hn_9_50_gt.le
        have hn_thresh : (240 / ε ^ 3) * p0 ^ (-41 / ε ^ 2) ≤ (n : ℝ) := by
          have hprod : p0 ^ (41 / ε ^ 2) * p0 ^ (-41 / ε ^ 2) = 1 := by
            rw [← Real.rpow_add hp0_pos]
            have : 41 / ε ^ 2 + -41 / ε ^ 2 = 0 := by ring
            rw [this, Real.rpow_zero]
          have hmul := mul_le_mul_of_nonneg_right h240_le (Real.rpow_pos_of_pos hp0_pos (-41 / ε ^ 2)).le
          rw [← hpow_calc] at hmul
          have hrhs : p0 ^ (41 / ε ^ 2) * (n : ℝ) * p0 ^ (-41 / ε ^ 2) = (n : ℝ) := by
            calc p0 ^ (41 / ε ^ 2) * (n : ℝ) * p0 ^ (-41 / ε ^ 2)
                = (n : ℝ) * (p0 ^ (41 / ε ^ 2) * p0 ^ (-41 / ε ^ 2)) := by ring
              _ = (n : ℝ) := by rw [hprod, mul_one]
          linarith only [hmul, hrhs]
        obtain ⟨S, hNR, hSq, _, _⟩ :=
          theorem1b_dense_universal_one G hε0 hε1 hp0_pos hp0_le1 hn_thresh hdense
        refine ⟨S, hNR, ?_⟩
        rw [mul_assoc, hpow_calc] at hSq
        have hq_ge : (2 : ℝ) / 3 ≤ 1 - 2 * ε / (3 * (1 + ε)) := by
          have h1 : 2 * ε / (3 * (1 + ε)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by linarith only [hε0]) (by norm_num)]; linarith only [hε1]
          linarith only [h1]
        have hexp_ge : (n : ℝ) ^ aT ≤ (n : ℝ) ^ ((9 : ℝ) / 50) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2])
          dsimp only [aT]; linarith only [hε2_le1]
        have hsq_n : (n : ℝ) ^ aT = (n : ℝ) ^ (ε ^ 2 / 100) * (n : ℝ) ^ (ε ^ 2 / 100) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [aT]; ring
        have hhalf : (n : ℝ) ^ (ε ^ 2 / 100) ≤ (2 : ℝ) / 3 * (n : ℝ) ^ aT := by
          rw [hsq_n]
          have hp : 0 < (n : ℝ) ^ (ε ^ 2 / 100) := Real.rpow_pos_of_pos hn_pos _
          nlinarith only [hn_pow_gt2, hp]
        have hstep : (2 : ℝ) / 3 * (n : ℝ) ^ aT ≤
            (1 - 2 * ε / (3 * (1 + ε))) * (n : ℝ) ^ ((9 : ℝ) / 50) :=
          mul_le_mul hq_ge hexp_ge (Real.rpow_pos_of_pos hn_pos _).le (by linarith only [hq_ge])
        linarith only [hhalf, hstep, hSq]
      · -- Sparse case: apply Turán's theorem
        push Not at hdense
        obtain ⟨I, hIindep, hIcard⟩ := turan_indep_set_pairDensity G hn2
        refine ⟨I, hIindep.isNearlyRegular (1 + ε), ?_⟩
        have hden_lt : pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 ≤ 2 * (n : ℝ) ^ (1 - aT) := by
          have h1 : pairDensity G Finset.univ * ((n : ℝ) - 1) ≤ p0 * (n : ℝ) := by
            have hpd_nn : 0 ≤ pairDensity G Finset.univ := pairDensity_nonneg G Finset.univ
            exact mul_le_mul hdense.le (by linarith) (by linarith only [hn_ge2]) hp0_pos.le
          have h2 : p0 * (n : ℝ) = (n : ℝ) ^ (1 - aT) := by
            dsimp only [p0]
            conv_rhs => rw [show 1 - aT = -aT + 1 by ring]
            rw [Real.rpow_add hn_pos, Real.rpow_one]
          have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - aT) :=
            Real.one_le_rpow (by linarith only [hn_ge2]) (by linarith only [haT_lt1])
          linarith only [h1, h2, h3]
        have hden_pos : 0 < pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 := by
          have : 0 ≤ pairDensity G Finset.univ := pairDensity_nonneg G Finset.univ
          nlinarith only [this, hn_ge2]
        have hdiv_ge : (n : ℝ) / (2 * (n : ℝ) ^ (1 - aT)) ≤
            (n : ℝ) / (pairDensity G Finset.univ * ((n : ℝ) - 1) + 1) :=
          div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt
        have hval : (n : ℝ) / (2 * (n : ℝ) ^ (1 - aT)) = (1 / 2) * (n : ℝ) ^ aT := by
          have hpow_ne : (n : ℝ) ^ (1 - aT) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          rw [div_eq_iff (mul_ne_zero (by norm_num) hpow_ne)]
          have hprod : (n : ℝ) ^ aT * (n : ℝ) ^ (1 - aT) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; simp
          linarith only [hprod]
        have hsq_n : (n : ℝ) ^ aT = (n : ℝ) ^ (ε ^ 2 / 100) * (n : ℝ) ^ (ε ^ 2 / 100) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [aT]; ring
        have hhalf : (n : ℝ) ^ (ε ^ 2 / 100) ≤ (1 / 2) * (n : ℝ) ^ aT := by
          rw [hsq_n]
          have hp : 0 < (n : ℝ) ^ (ε ^ 2 / 100) := Real.rpow_pos_of_pos hn_pos _
          nlinarith only [hn_pow_gt2, hp]
        linarith only [hhalf, hval, hdiv_ge, hIcard]

/-- **Theorem 2B (Improved General AKS — Sharp `4 / (27 + O(ε))` Form, Explicit Finite-`n`):**
For every `ε ∈ (0, 1]` and every finite simple graph `G` on
`n ≥ (240 / ε^3)^((2 * C_rat ε + 3 * ε^2) / (3 * ε^2))` vertices,
`G` contains a `(1 + ε)`-nearly regular induced subgraph of order
`≥ n^(ε^2 / (C_rat ε + 2 * ε^2))` (with limiting exponent `(4 / 27) * ε^2` as `ε → 0⁺`). -/
theorem theorem2b_general_sharp (G : SimpleGraph V) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : (240 / ε ^ 3) ^ ((2 * C_rat ε + 3 * ε ^ 2) / (3 * ε ^ 2)) ≤ (Fintype.card V : ℝ)) :
    ∃ S : Finset V,
      IsNearlyRegular G S (1 + ε) ∧
      (Fintype.card V : ℝ) ^ (ε ^ 2 / (C_rat ε + 2 * ε ^ 2)) ≤ (S.card : ℝ) := by
  set n : ℕ := Fintype.card V
  set C : ℝ := C_rat ε
  have hC_gt : 27 / 4 < C := C_rat_gt_27_4 hε0
  have hC_le : C ≤ 41 := C_rat_le_41 hε0 hε1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  set a : ℝ := ε ^ 2 / (C + 3 / 2 * ε ^ 2)
  set a' : ℝ := ε ^ 2 / (C + 2 * ε ^ 2)
  have ha_pos : 0 < a := by positivity
  have ha'_pos : 0 < a' := by positivity
  have ha_le : a ≤ 4 / 33 := by
    dsimp only [a]
    rw [div_le_div_iff₀ (by linarith only [hC_gt, hε2_pos]) (by norm_num)]
    linarith only [hC_gt, hε2_le1]
  have h3a_inv : (2 * C + 3 * ε ^ 2) / (3 * ε ^ 2) = 1 / (3 / 2 * a) := by
    dsimp only [a]; field_simp [hε2_pos.ne', (by linarith only [hC_gt, hε2_pos] : C + 3 / 2 * ε ^ 2 ≠ 0)]
  have h240_ge : (240 : ℝ) ≤ 240 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
  have h240_pos : (0 : ℝ) < 240 / ε ^ 3 := by positivity
  have hexp_ge1 : (1 : ℝ) ≤ (2 * C + 3 * ε ^ 2) / (3 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ε ^ 2)]; linarith only [hC_gt]
  have hn_ge_240 : (240 : ℝ) ≤ (n : ℝ) := by
    have h1 : (240 / ε ^ 3) ^ (1 : ℝ) ≤ (240 / ε ^ 3) ^ ((2 * C + 3 * ε ^ 2) / (3 * ε ^ 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [h240_ge]) hexp_ge1
    rw [Real.rpow_one] at h1
    linarith only [h240_ge, h1, hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge_240]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_240]
    exact_mod_cast this
  have hn_32a : 240 / ε ^ 3 ≤ (n : ℝ) ^ (3 / 2 * a) := by
    have hpow := Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ 3 / 2 * a)
    rw [← Real.rpow_mul h240_pos.le, h3a_inv] at hpow
    have hcancel : (1 / (3 / 2 * a)) * (3 / 2 * a) = 1 := by field_simp [ha_pos.ne']
    rwa [hcancel, Real.rpow_one] at hpow
  set p0 : ℝ := (n : ℝ) ^ (-a)
  have hp0_pos : 0 < p0 := Real.rpow_pos_of_pos hn_pos _
  have hp0_le1 : p0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn_ge_240]) (by linarith only [ha_pos])
  by_cases hdense : p0 ≤ pairDensity G Finset.univ
  · -- Dense case: apply Theorem 1A
    have hpow_calc : p0 ^ (C / ε ^ 2) * (n : ℝ) = (n : ℝ) ^ (3 / 2 * a) := by
      dsimp only [p0]
      rw [← Real.rpow_mul hn_pos.le]
      have hexp : -a * (C / ε ^ 2) + 1 = 3 / 2 * a := by
        dsimp only [a]
        field_simp [hε2_pos.ne', (by linarith only [hC_gt, hε2_pos] : C + 3 / 2 * ε ^ 2 ≠ 0)]
        ring
      rw [← hexp, Real.rpow_add hn_pos, Real.rpow_one]
    have hn_thresh : (240 / ε ^ 3) * p0 ^ (-C / ε ^ 2) ≤ (n : ℝ) := by
      have hprod : p0 ^ (C / ε ^ 2) * p0 ^ (-C / ε ^ 2) = 1 := by
        rw [← Real.rpow_add hp0_pos]
        have : C / ε ^ 2 + -C / ε ^ 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_right hn_32a (Real.rpow_pos_of_pos hp0_pos (-C / ε ^ 2)).le
      rw [← hpow_calc] at hmul
      have hrhs : p0 ^ (C / ε ^ 2) * (n : ℝ) * p0 ^ (-C / ε ^ 2) = (n : ℝ) := by
        calc p0 ^ (C / ε ^ 2) * (n : ℝ) * p0 ^ (-C / ε ^ 2)
            = (n : ℝ) * (p0 ^ (C / ε ^ 2) * p0 ^ (-C / ε ^ 2)) := by ring
          _ = (n : ℝ) := by rw [hprod, mul_one]
      linarith only [hmul, hrhs]
    obtain ⟨S, hNR, hSq, _, _, _⟩ := theorem1a_dense_sharp G hε0 hε1 hp0_pos hp0_le1 hn_thresh hdense
    refine ⟨S, hNR, ?_⟩
    rw [mul_assoc, hpow_calc] at hSq
    have hq_ge : (2 : ℝ) / 3 ≤ 1 - 2 * ε / (3 * (1 + ε)) := by
      have h1 : 2 * ε / (3 * (1 + ε)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith only [hε0]) (by norm_num)]; linarith only [hε1]
      linarith only [h1]
    have hna_half : (3 : ℝ) / 2 ≤ (n : ℝ) ^ (1 / 2 * a) := by
      have hcube : ((3 : ℝ) / 2) ^ 3 ≤ (n : ℝ) ^ (3 / 2 * a) := by
        have hnum : ((3 : ℝ) / 2) ^ 3 ≤ 240 := by norm_num
        linarith only [hnum, h240_ge, hn_32a]
      have hrew : ((n : ℝ) ^ (1 / 2 * a)) ^ (3 : ℕ) = (n : ℝ) ^ (3 / 2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      rw [← hrew] at hcube
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_pos_of_pos hn_pos _).le hcube
    have hna'_le_na : (n : ℝ) ^ a' ≤ (n : ℝ) ^ a := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge_240])
      dsimp only [a, a']
      exact div_le_div_of_nonneg_left hε2_pos.le (by linarith only [hC_gt, hε2_pos]) (by linarith only [hε2_pos])
    have hsplit : (n : ℝ) ^ (3 / 2 * a) = (n : ℝ) ^ (1 / 2 * a) * (n : ℝ) ^ a := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : (n : ℝ) ^ a ≤ (2 / 3) * (n : ℝ) ^ (3 / 2 * a) := by
      rw [hsplit]
      have hp : 0 ≤ (n : ℝ) ^ a := (Real.rpow_pos_of_pos hn_pos _).le
      nlinarith only [hna_half, hp]
    have h2 : (2 / 3) * (n : ℝ) ^ (3 / 2 * a) ≤ (1 - 2 * ε / (3 * (1 + ε))) * (n : ℝ) ^ (3 / 2 * a) :=
      mul_le_mul_of_nonneg_right hq_ge (Real.rpow_pos_of_pos hn_pos _).le
    linarith only [hna'_le_na, h1, h2, hSq]
  · -- Sparse case: Turán's theorem + n^(a - a') ≥ 1 + n^(-(1 - a))
    push Not at hdense
    obtain ⟨I, hIindep, hIcard⟩ := turan_indep_set_pairDensity G hn2
    refine ⟨I, hIindep.isNearlyRegular (1 + ε), ?_⟩
    have hden_le : pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 ≤ (n : ℝ) ^ (1 - a) + 1 := by
      have h1 : pairDensity G Finset.univ * ((n : ℝ) - 1) ≤ p0 * (n : ℝ) :=
        mul_le_mul hdense.le (by linarith) (by linarith only [hn_ge_240]) hp0_pos.le
      have h2 : p0 * (n : ℝ) = (n : ℝ) ^ (1 - a) := by
        dsimp only [p0]
        conv_rhs => rw [show 1 - a = -a + 1 by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      linarith only [h1, h2]
    have hden_pos : 0 < pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 := by
      have : 0 ≤ pairDensity G Finset.univ := pairDensity_nonneg G Finset.univ
      nlinarith only [this, hn_ge_240]
    have hdiv_ge : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) :=
      (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_le).trans hIcard
    -- Show (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) + 1) ≤ (n : ℝ)
    -- Equivalently: (n : ℝ) ^ (1 - a) + 1 ≤ (n : ℝ) ^ (1 - a'), i.e., 1 + n^(-(1-a)) ≤ n^(a - a')
    have hlog_n : (10 / (3 * a)) ≤ Real.log (n : ℝ) := by
      have hlog1 := Real.log_le_log (by positivity) hn_32a
      rw [Real.log_rpow hn_pos] at hlog1
      have hlog2 : (5 : ℝ) ≤ Real.log (240 / ε ^ 3) := by
        have h240_le : Real.log 240 ≤ Real.log (240 / ε ^ 3) :=
          Real.log_le_log (by norm_num) h240_ge
        linarith only [log_240_gt_five, h240_le]
      rw [div_le_iff₀ (by positivity : 0 < 3 * a)]
      linarith only [hlog1, hlog2]
    have hhalf_log : 11 / ε ^ 2 ≤ (1 / 2) * Real.log (n : ℝ) := by
      have h1 : 27 / (4 * ε ^ 2) < 1 / a := by
        dsimp only [a]
        rw [one_div_div, div_lt_div_iff₀ (by positivity) hε2_pos]
        nlinarith only [hC_gt, hε2_pos]
      have h2 : (5 / 3) * (27 / (4 * ε ^ 2)) ≤ (1 / 2) * (10 / (3 * a)) := by
        have : (1 / 2) * (10 / (3 * a)) = (5 / 3) * (1 / a) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1.le (by norm_num)
      have h3 : 11 / ε ^ 2 ≤ (5 / 3) * (27 / (4 * ε ^ 2)) := by
        have : (5 / 3) * (27 / (4 * ε ^ 2)) = 45 / (4 * ε ^ 2) := by ring
        rw [this, div_le_div_iff₀ hε2_pos (by positivity)]
        linarith only [hε2_pos]
      linarith only [h3, h2, hlog_n]
    have hn_1a_ge : 60 / ε ^ 2 ≤ (n : ℝ) ^ (1 - a) := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge_240]) (by linarith only [ha_le])
      have h2 : Real.exp (11 / ε ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr (by linarith only [hhalf_log])
      exact (exp_11_ge_60 hε0 hε1).trans (h2.trans h1)
    have hdiff_log : 5 * ε ^ 2 / 129 ≤ (a - a') * Real.log (n : ℝ) := by
      have hsub : a - a' = a * ε ^ 2 / (2 * (C + 2 * ε ^ 2)) := by
        dsimp only [a, a']
        field_simp [(by linarith only [hC_gt, hε2_pos] : C + 3 / 2 * ε ^ 2 ≠ 0),
          (by linarith only [hC_gt, hε2_pos] : C + 2 * ε ^ 2 ≠ 0)]
        ring
      have hsub_ge : a * ε ^ 2 / 86 ≤ a - a' := by
        rw [hsub]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith only [hC_gt, hε2_pos])
          (by linarith only [hC_le, hε2_le1])
      have hmul := mul_le_mul hsub_ge hlog_n (by positivity) (by
        rw [hsub]; positivity)
      have hval : (a * ε ^ 2 / 86) * (10 / (3 * a)) = 5 * ε ^ 2 / 129 := by
        field_simp [ha_pos.ne']; ring
      linarith only [hmul, hval]
    have hprod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul hn_1a_ge hdiff_log (by positivity) (by positivity)
      have hval : (60 / ε ^ 2) * (5 * ε ^ 2 / 129) = 300 / 129 := by field_simp [hε2_pos.ne']; ring
      have hnum : (1 : ℝ) ≤ 300 / 129 := by norm_num
      linarith only [hmul, hval, hnum]
    have hna_sub : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      have := Real.add_one_le_exp ((a - a') * Real.log (n : ℝ))
      linarith only [this]
    have htarget : (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) + 1) ≤ (n : ℝ) := by
      have h1 : (n : ℝ) ^ (1 - a) + 1 ≤ (n : ℝ) ^ (1 - a) * (n : ℝ) ^ (a - a') := by
        have h2 : (n : ℝ) ^ (1 - a) * (1 + (a - a') * Real.log (n : ℝ)) ≤
            (n : ℝ) ^ (1 - a) * (n : ℝ) ^ (a - a') :=
          mul_le_mul_of_nonneg_left hna_sub (Real.rpow_pos_of_pos hn_pos _).le
        linarith only [hprod_ge1, h2]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos a').le
      have hrew : (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) * (n : ℝ) ^ (a - a')) = (n : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        have : a' + (1 - a) + (a - a') = 1 := by ring
        rw [this, Real.rpow_one]
      linarith only [hmul, hrew]
    have hfin : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact htarget
    linarith only [hfin, hdiv_ge]

/-- **Corollary 2.1 (Sharp Dichotomy — `8/81` Independent Set vs `(1 - ε) * n^(1/3)`):**
For every `ε ∈ (0, 1]` and every finite simple graph `G` on `n ≥ (240 / ε^3)^3` vertices,
EITHER `G` contains an independent set of size `≥ n^(2 * ε^2 / (3 * C_rat ε + ε^2))`
OR `G` contains a `(1 + ε)`-nearly regular induced subgraph `S*` with `δ(G[S*]) ≥ 1` and
`|S*| > (1 - 2ε/(3(1+ε))) * n^(1/3) > (1 - ε) * n^(1/3)`. -/
theorem corollary2_1_dichotomy (G : SimpleGraph V) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : (240 / ε ^ 3) ^ (3 : ℕ) ≤ (Fintype.card V : ℝ)) :
    (∃ I : Finset V, IsIndepSet G I ∧
      (Fintype.card V : ℝ) ^ (2 * ε ^ 2 / (3 * C_rat ε + ε ^ 2)) ≤ (I.card : ℝ)) ∨
    (∃ S : Finset V, IsNearlyRegular G S (1 + ε) ∧ (∀ v ∈ S, 1 ≤ degIn G S v) ∧
      (1 - 2 * ε / (3 * (1 + ε))) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) < (S.card : ℝ) ∧
      (1 - ε) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) < (S.card : ℝ)) := by
  set n : ℕ := Fintype.card V
  set C : ℝ := C_rat ε
  have hC_gt : 27 / 4 < C := C_rat_gt_27_4 hε0
  have hC_le : C ≤ 41 := C_rat_le_41 hε0 hε1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have h240_ge : (240 : ℝ) ≤ 240 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
  have h240_pos : (0 : ℝ) < 240 / ε ^ 3 := by positivity
  have hn_ge_cube : (240 : ℝ) ^ 3 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h240_ge 3).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge_cube]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_cube]
    exact_mod_cast this
  have hn_third : 240 / ε ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (240 / ε ^ 3) 3, ← Real.rpow_mul h240_pos.le] at hpow
    have h1 : (3 : ℕ) * ((1 : ℝ) / 3) = 1 := by norm_num
    rwa [h1, Real.rpow_one] at hpow
  set ad : ℝ := 2 * ε ^ 2 / (3 * C)
  set ad' : ℝ := 2 * ε ^ 2 / (3 * C + ε ^ 2)
  have had_pos : 0 < ad := by positivity
  have had_lt : ad < 1 / 3 := by
    dsimp only [ad]
    rw [div_lt_div_iff₀ (by linarith only [hC_gt]) (by norm_num)]
    linarith only [hC_gt, hε2_le1]
  set p0 : ℝ := (n : ℝ) ^ (-ad)
  have hp0_pos : 0 < p0 := Real.rpow_pos_of_pos hn_pos _
  have hp0_le1 : p0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn_ge_cube]) (by linarith only [had_pos])
  by_cases hdense : p0 ≤ pairDensity G Finset.univ
  · -- Dense case: Theorem 1A gives (1 - ε) * n^(1/3)
    right
    have hpow_calc : p0 ^ (C / ε ^ 2) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp only [p0]
      rw [← Real.rpow_mul hn_pos.le]
      have hexp : -ad * (C / ε ^ 2) + 1 = 1 / 3 := by
        dsimp only [ad]
        field_simp [hε2_pos.ne', (by linarith only [hC_gt] : C ≠ 0)]
        ring
      rw [← hexp, Real.rpow_add hn_pos, Real.rpow_one]
    have hn_thresh : (240 / ε ^ 3) * p0 ^ (-C / ε ^ 2) ≤ (n : ℝ) := by
      have hprod : p0 ^ (C / ε ^ 2) * p0 ^ (-C / ε ^ 2) = 1 := by
        rw [← Real.rpow_add hp0_pos]
        have : C / ε ^ 2 + -C / ε ^ 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_right hn_third (Real.rpow_pos_of_pos hp0_pos (-C / ε ^ 2)).le
      rw [← hpow_calc] at hmul
      have hrhs : p0 ^ (C / ε ^ 2) * (n : ℝ) * p0 ^ (-C / ε ^ 2) = (n : ℝ) := by
        calc p0 ^ (C / ε ^ 2) * (n : ℝ) * p0 ^ (-C / ε ^ 2)
            = (n : ℝ) * (p0 ^ (C / ε ^ 2) * p0 ^ (-C / ε ^ 2)) := by ring
          _ = (n : ℝ) := by rw [hprod, mul_one]
      linarith only [hmul, hrhs]
    obtain ⟨S, hNR, hSq, hS1ε, _, hdeg⟩ :=
      theorem1a_dense_sharp G hε0 hε1 hp0_pos hp0_le1 hn_thresh hdense
    rw [mul_assoc, hpow_calc] at hSq hS1ε
    exact ⟨S, hNR, hdeg, hSq, hS1ε⟩
  · -- Sparse case: Turán's theorem
    left
    push Not at hdense
    obtain ⟨I, hIindep, hIcard⟩ := turan_indep_set_pairDensity G hn2
    refine ⟨I, hIindep, ?_⟩
    have hden_le : pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 ≤ (n : ℝ) ^ (1 - ad) + 1 := by
      have h1 : pairDensity G Finset.univ * ((n : ℝ) - 1) ≤ p0 * (n : ℝ) :=
        mul_le_mul hdense.le (by linarith) (by linarith only [hn_ge_cube]) hp0_pos.le
      have h2 : p0 * (n : ℝ) = (n : ℝ) ^ (1 - ad) := by
        dsimp only [p0]
        conv_rhs => rw [show 1 - ad = -ad + 1 by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      linarith only [h1, h2]
    have hden_pos : 0 < pairDensity G Finset.univ * ((n : ℝ) - 1) + 1 := by
      have : 0 ≤ pairDensity G Finset.univ := pairDensity_nonneg G Finset.univ
      nlinarith only [this, hn_ge_cube]
    have hdiv_ge : (n : ℝ) / ((n : ℝ) ^ (1 - ad) + 1) ≤ (I.card : ℝ) :=
      (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_le).trans hIcard
    -- Show n^(1 - ad) * (ad - ad') * log n ≥ 1
    have hn_1ad_ge : 57600 / ε ^ 6 ≤ (n : ℝ) ^ (1 - ad) := by
      have h1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 - ad) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge_cube]) (by linarith only [had_lt])
      have h2 : (240 / ε ^ 3) ^ (2 : ℕ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have hsq := pow_le_pow_left₀ h240_pos.le hn_third 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hn_pos.le] at hsq
        have : ((1 : ℝ) / 3) * (2 : ℕ) = 2 / 3 := by norm_num
        rwa [this] at hsq
      have hval : (240 / ε ^ 3) ^ (2 : ℕ) = 57600 / ε ^ 6 := by ring
      linarith only [hval, h2, h1]
    have hdiff_ge : ε ^ 4 / 7626 ≤ ad - ad' := by
      have hsub : ad - ad' = 2 * ε ^ 4 / (3 * C * (3 * C + ε ^ 2)) := by
        dsimp only [ad, ad']
        field_simp [(by linarith only [hC_gt] : C ≠ 0),
          (by linarith only [hC_gt, hε2_pos] : 3 * C + ε ^ 2 ≠ 0)]
        ring
      rw [hsub]
      have hden_le : 3 * C * (3 * C + ε ^ 2) ≤ 123 * 124 := by
        have h1 : 3 * C ≤ 123 := by linarith only [hC_le]
        have h2 : 3 * C + ε ^ 2 ≤ 124 := by linarith only [hC_le, hε2_le1]
        exact mul_le_mul h1 h2 (by linarith only [hC_gt, hε2_pos]) (by norm_num)
      have hstep : 2 * ε ^ 4 / (123 * 124) ≤ 2 * ε ^ 4 / (3 * C * (3 * C + ε ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      have hval : 2 * ε ^ 4 / (123 * 124) = ε ^ 4 / 7626 := by ring
      linarith only [hval, hstep]
    have hlog_n : (15 : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((240 : ℝ) ^ 3) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hn_ge_cube
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [log_240_gt_five, h1]
    have hprod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ad) * ((ad - ad') * Real.log (n : ℝ)) := by
      have h1 : (ε ^ 4 / 7626) * 15 ≤ (ad - ad') * Real.log (n : ℝ) :=
        mul_le_mul hdiff_ge hlog_n (by norm_num) (by linarith only [hdiff_ge, (by positivity : (0 : ℝ) ≤ ε ^ 4 / 7626)])
      have h2 := mul_le_mul hn_1ad_ge h1 (by positivity) (by positivity)
      have hval : (57600 / ε ^ 6) * ((ε ^ 4 / 7626) * 15) = (864000 / 7626) / ε ^ 2 := by
        field_simp [hε0.ne']; ring
      have hge1 : (1 : ℝ) ≤ (864000 / 7626) / ε ^ 2 := by
        rw [le_div_iff₀ hε2_pos]; linarith only [hε2_le1]
      linarith only [h2, hval, hge1]
    have hna_sub : 1 + (ad - ad') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ad - ad') := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
      have := Real.add_one_le_exp ((ad - ad') * Real.log (n : ℝ))
      linarith only [this]
    have htarget : (n : ℝ) ^ ad' * ((n : ℝ) ^ (1 - ad) + 1) ≤ (n : ℝ) := by
      have h1 : (n : ℝ) ^ (1 - ad) + 1 ≤ (n : ℝ) ^ (1 - ad) * (n : ℝ) ^ (ad - ad') := by
        have h2 : (n : ℝ) ^ (1 - ad) * (1 + (ad - ad') * Real.log (n : ℝ)) ≤
            (n : ℝ) ^ (1 - ad) * (n : ℝ) ^ (ad - ad') :=
          mul_le_mul_of_nonneg_left hna_sub (Real.rpow_pos_of_pos hn_pos _).le
        linarith only [hprod_ge1, h2]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos ad').le
      have hrew : (n : ℝ) ^ ad' * ((n : ℝ) ^ (1 - ad) * (n : ℝ) ^ (ad - ad')) = (n : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        have : ad' + (1 - ad) + (ad - ad') = 1 := by ring
        rw [this, Real.rpow_one]
      linarith only [hmul, hrew]
    have hfin : (n : ℝ) ^ ad' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - ad) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact htarget
    linarith only [hfin, hdiv_ge]

end MainTheorems

end ImprovedAKS
