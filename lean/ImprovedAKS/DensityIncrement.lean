import ImprovedAKS.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 1: Constant-Shrinkage Density Increment

Deterministic strong-induction density increment lemma with constant shrinkage factor `q ∈ (0, 1)`.
Uses internal quadratic density `ρ(G, S) = twoEdges G S / |S|^2`, which cancels the
`1 - 1/|S|` factor against the standard AKS pair density `d(G, S) = twoEdges G S / (|S|(|S|-1))`
with zero `O(1/n)` loss.
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

variable {V : Type*}

/-- The `(q, ε₀)` constant-shrinkage density cap `(⋆_ρ)` on a vertex subset `W`:
every subset `A ⊆ W` with `|A| ≥ q * |W|` satisfies `ρ(G, A) ≤ (1 + ε₀) * ρ(G, W)`,
equivalently `twoEdges G A ≤ (|A| / |W|)^2 * (1 + ε₀) * twoEdges G W`. -/
def HasDensityCap (G : SimpleGraph V) (W : Finset V) (q ε₀ : ℝ) : Prop :=
  ∀ A ⊆ W, q * (W.card : ℝ) ≤ (A.card : ℝ) →
    (twoEdges G A : ℝ) ≤ ((A.card : ℝ) / (W.card : ℝ)) ^ 2 * (1 + ε₀) * (twoEdges G W : ℝ)

lemma quadDensity_eq_one_sub_inv_mul_pairDensity (G : SimpleGraph V) {S : Finset V}
    (hS : 2 ≤ S.card) :
    quadDensity G S = (1 - 1 / (S.card : ℝ)) * pairDensity G S := by
  unfold quadDensity pairDensity
  have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hne1 : (S.card : ℝ) ≠ 0 := by linarith
  have hne2 : (S.card : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne1, hne2]

lemma quadDensity_le_one_sub_inv [DecidableEq V] (G : SimpleGraph V) {S : Finset V} (hS : 1 ≤ S.card) :
    quadDensity G S ≤ 1 - 1 / (S.card : ℝ) := by
  unfold quadDensity
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
  have hle : (twoEdges G S : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast twoEdges_le_mul_sub_one G S
  rw [Nat.cast_mul, Nat.cast_sub hS, Nat.cast_one] at hle
  have hne : (S.card : ℝ) ≠ 0 := by linarith
  rw [div_le_iff₀ hpos]
  have hEq : (1 - 1 / (S.card : ℝ)) * (S.card : ℝ) ^ 2 = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    field_simp [hne]
  linarith

lemma hasDensityCap_of_quadDensity {G : SimpleGraph V} {W : Finset V} {q ε₀ : ℝ}
    (hW : 0 < W.card)
    (hcap : ∀ A ⊆ W, q * (W.card : ℝ) ≤ (A.card : ℝ) →
      quadDensity G A ≤ (1 + ε₀) * quadDensity G W) :
    HasDensityCap G W q ε₀ := by
  intro A hAW hAcard
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW
  by_cases hA0 : A.card = 0
  · have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hAempty
    simp [twoEdges_empty]
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    have hq := hcap A hAW hAcard
    rw [twoEdges_eq_quadDensity_mul (Nat.pos_of_ne_zero hA0), twoEdges_eq_quadDensity_mul hW]
    have hmul : quadDensity G A * (A.card : ℝ) ^ 2 ≤
        (1 + ε₀) * quadDensity G W * (A.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    have hring : ((A.card : ℝ) / (W.card : ℝ)) ^ 2 * (1 + ε₀) *
        (quadDensity G W * (W.card : ℝ) ^ 2) =
        (1 + ε₀) * quadDensity G W * (A.card : ℝ) ^ 2 := by
      field_simp [hWpos.ne']
    linarith

/-- Core strong-induction density increment on `quadDensity`. -/
private lemma density_increment_core (G : SimpleGraph V) {q ε₀ : ℝ}
    (hq0 : 0 < q) (hε₀ : 0 < ε₀) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → 0 < quadDensity G S →
      ∃ W ⊆ S, ∃ k : ℕ,
        (1 + ε₀) ^ k * quadDensity G S ≤ quadDensity G W ∧
        q ^ k * (S.card : ℝ) ≤ (W.card : ℝ) ∧
        (∀ A ⊆ W, q * (W.card : ℝ) ≤ (A.card : ℝ) →
          quadDensity G A ≤ (1 + ε₀) * quadDensity G W) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hScard hρS
    by_cases hex : ∃ A ⊆ S, q * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        (1 + ε₀) * quadDensity G S < quadDensity G A
    · obtain ⟨A, hAS, hAcard, hAρ⟩ := hex
      have hAneS : A ≠ S := by
        intro hEq
        subst hEq
        nlinarith
      have hAlt : A.card < n := by
        rw [← hScard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAneS⟩)
      have hρA : 0 < quadDensity G A := lt_trans (by nlinarith) hAρ
      obtain ⟨W, hWA, k, hWρ, hWcard, hWcap⟩ := ih A.card hAlt A rfl hρA
      refine ⟨W, hWA.trans hAS, k + 1, ?_, ?_, hWcap⟩
      · calc (1 + ε₀) ^ (k + 1) * quadDensity G S
            = (1 + ε₀) ^ k * ((1 + ε₀) * quadDensity G S) := by ring
          _ ≤ (1 + ε₀) ^ k * quadDensity G A :=
              mul_le_mul_of_nonneg_left hAρ.le (pow_nonneg (by linarith) k)
          _ ≤ quadDensity G W := hWρ
      · calc q ^ (k + 1) * (S.card : ℝ)
            = q ^ k * (q * (S.card : ℝ)) := by ring
          _ ≤ q ^ k * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_left hAcard (pow_nonneg hq0.le k)
          _ ≤ (W.card : ℝ) := hWcard
    · push Not at hex
      exact ⟨S, Finset.Subset.refl S, 0, by simp, by simp, hex⟩

/-- **Lemma 1 (Constant-Shrinkage Density Increment):**
Given any finite subset `V₀` of size `≥ 2` with `pairDensity G V₀ ≥ p > 0`, shrinkage factor
`q ∈ (0, 1)`, and increment `ε₀ > 0`, there exist `W ⊆ V₀` and `k : ℕ` such that:
1. `2 ≤ W.card` and `0 < twoEdges G W` (hence `1 ≤ edgeCount G W`),
2. `pairDensity G W ≥ p` and `(1 + ε₀)^k * quadDensity G V₀ ≤ quadDensity G W`,
3. `(k : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε₀)` (exact floor bound, zero `+1` loss),
4. `(W.card : ℝ) ≥ q ^ k * (V₀.card : ℝ) ≥ p ^ (Real.log (1 / q) / Real.log (1 + ε₀)) * (V₀.card : ℝ)`,
5. `HasDensityCap G W q ε₀` (`(⋆_ρ)` holds on `W`). -/
theorem lemma1_density_increment [DecidableEq V] (G : SimpleGraph V) (V₀ : Finset V)
    (hV₀ : 2 ≤ V₀.card) {p q ε₀ : ℝ}
    (hp : 0 < p) (hd : p ≤ pairDensity G V₀)
    (hq0 : 0 < q) (hq1 : q < 1) (hε₀ : 0 < ε₀) :
    ∃ W ⊆ V₀, ∃ k : ℕ,
      2 ≤ W.card ∧
      0 < twoEdges G W ∧
      p ≤ pairDensity G W ∧
      (1 + ε₀) ^ k * quadDensity G V₀ ≤ quadDensity G W ∧
      (k : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε₀) ∧
      q ^ k * (V₀.card : ℝ) ≤ (W.card : ℝ) ∧
      p ^ (Real.log (1 / q) / Real.log (1 + ε₀)) * (V₀.card : ℝ) ≤ (W.card : ℝ) ∧
      HasDensityCap G W q ε₀ := by
  have hV₀_r : (2 : ℝ) ≤ (V₀.card : ℝ) := by exact_mod_cast hV₀
  have hfactorV₀_pos : 0 < 1 - 1 / (V₀.card : ℝ) := by
    have : 1 / (V₀.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hρV₀_eq := quadDensity_eq_one_sub_inv_mul_pairDensity G hV₀
  have hρV₀_pos : 0 < quadDensity G V₀ := by
    rw [hρV₀_eq]
    exact mul_pos hfactorV₀_pos (lt_of_lt_of_le hp hd)
  obtain ⟨W, hWV₀, k, hWρ, hWcard, hWcap⟩ :=
    density_increment_core G hq0 hε₀ V₀.card V₀ rfl hρV₀_pos
  have hpow_ge_one : (1 : ℝ) ≤ (1 + ε₀) ^ k := one_le_pow₀ (by linarith)
  have hρW_pos : 0 < quadDensity G W :=
    lt_of_lt_of_le (by nlinarith) hWρ
  have hW2 : 2 ≤ W.card := card_ge_two_of_quadDensity_pos hρW_pos
  have hWtwo_pos : 0 < twoEdges G W := by
    by_contra h
    have h0 : twoEdges G W = 0 := by omega
    unfold quadDensity at hρW_pos
    simp [h0] at hρW_pos
  have hW_le_V₀ : (W.card : ℝ) ≤ (V₀.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hWV₀
  have hW_r : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW2
  have hfactorW_pos : 0 < 1 - 1 / (W.card : ℝ) := by
    have : 1 / (W.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hfactor_le : 1 - 1 / (W.card : ℝ) ≤ 1 - 1 / (V₀.card : ℝ) := by
    have : 1 / (V₀.card : ℝ) ≤ 1 / (W.card : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  -- pairDensity G W ≥ p
  have hdW : p ≤ pairDensity G W := by
    have hρW_eq := quadDensity_eq_one_sub_inv_mul_pairDensity G hW2
    have h1 : (1 - 1 / (V₀.card : ℝ)) * p ≤ (1 - 1 / (W.card : ℝ)) * pairDensity G W := by
      calc (1 - 1 / (V₀.card : ℝ)) * p
          ≤ (1 - 1 / (V₀.card : ℝ)) * pairDensity G V₀ :=
            mul_le_mul_of_nonneg_left hd hfactorV₀_pos.le
        _ = quadDensity G V₀ := hρV₀_eq.symm
        _ ≤ (1 + ε₀) ^ k * quadDensity G V₀ := le_mul_of_one_le_left hρV₀_pos.le hpow_ge_one
        _ ≤ quadDensity G W := hWρ
        _ = (1 - 1 / (W.card : ℝ)) * pairDensity G W := hρW_eq
    have hdW_nonneg : 0 ≤ pairDensity G W := pairDensity_nonneg G W
    have h2 : (1 - 1 / (W.card : ℝ)) * pairDensity G W ≤
        (1 - 1 / (V₀.card : ℝ)) * pairDensity G W :=
      mul_le_mul_of_nonneg_right hfactor_le hdW_nonneg
    nlinarith
  -- (1 + ε₀)^k * p ≤ 1 (exact cancellation of (1 - 1/|V₀|))
  have hpow_p : (1 + ε₀) ^ k * p ≤ 1 := by
    have h1 : (1 + ε₀) ^ k * ((1 - 1 / (V₀.card : ℝ)) * p) ≤ 1 - 1 / (V₀.card : ℝ) := by
      calc (1 + ε₀) ^ k * ((1 - 1 / (V₀.card : ℝ)) * p)
          ≤ (1 + ε₀) ^ k * ((1 - 1 / (V₀.card : ℝ)) * pairDensity G V₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hfactorV₀_pos.le)
              (pow_nonneg (by linarith) k)
        _ = (1 + ε₀) ^ k * quadDensity G V₀ := by rw [← hρV₀_eq]
        _ ≤ quadDensity G W := hWρ
        _ ≤ 1 - 1 / (W.card : ℝ) := quadDensity_le_one_sub_inv G (by omega)
        _ ≤ 1 - 1 / (V₀.card : ℝ) := hfactor_le
    nlinarith
  -- Step count bound: k ≤ log(1/p) / log(1 + ε₀)
  have hlogε₀_pos : 0 < Real.log (1 + ε₀) := Real.log_pos (by linarith)
  have hk_bound : (k : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε₀) := by
    rw [le_div_iff₀ hlogε₀_pos]
    have hpow_le : (1 + ε₀) ^ k ≤ 1 / p := by
      rw [le_div_iff₀ hp]
      exact hpow_p
    have hlog := Real.log_le_log (pow_pos (by linarith) k) hpow_le
    rwa [Real.log_pow] at hlog
  -- Power bound: p^(log(1/q) / log(1 + ε₀)) ≤ q^k
  have hpow_q : p ^ (Real.log (1 / q) / Real.log (1 + ε₀)) ≤ q ^ k := by
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have hmul : (Real.log (1 / p) / Real.log (1 + ε₀)) * Real.log q ≤ (k : ℝ) * Real.log q :=
      mul_le_mul_of_nonpos_right hk_bound hlogq_neg.le
    have hLHS : Real.log p * (Real.log (1 / q) / Real.log (1 + ε₀)) =
        (Real.log (1 / p) / Real.log (1 + ε₀)) * Real.log q := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    rw [Real.rpow_def_of_pos hp, hLHS]
    have hqk : q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq0 k)]
    rw [hqk]
    exact Real.exp_le_exp.mpr hmul
  have hWcard_pow : p ^ (Real.log (1 / q) / Real.log (1 + ε₀)) * (V₀.card : ℝ) ≤ (W.card : ℝ) := by
    calc p ^ (Real.log (1 / q) / Real.log (1 + ε₀)) * (V₀.card : ℝ)
        ≤ q ^ k * (V₀.card : ℝ) := mul_le_mul_of_nonneg_right hpow_q (Nat.cast_nonneg _)
      _ ≤ (W.card : ℝ) := hWcard
  exact ⟨W, hWV₀, k, hW2, hWtwo_pos, hdW, hWρ, hk_bound, hWcard, hWcard_pow,
    hasDensityCap_of_quadDensity (by omega) hWcap⟩

end ImprovedAKS
