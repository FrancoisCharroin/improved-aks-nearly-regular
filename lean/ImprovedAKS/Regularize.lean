import ImprovedAKS.DensityIncrement

/-!
# Lemma 2: Retained-`e₁` Degree-Regularization Lemma

Formalization of both:
- **Part (a)** (`lemma2a_regularize_exact`): Exact integer-level deterministic double-counting
  + iterative low-degree peeling on any subset `W` satisfying `HasDensityCap G W q ε₀`,
  matching the exact `δ₊` and `δ₋` formulas in the companion manuscript.
- **Part (b)** (`lemma2b_regularize_sharp`): Zero-`Real.sqrt` rational instantiation valid
  for ALL `ε ∈ (0, 1]` and ALL `|W| ≥ 240 / ε^3`, yielding a `(1 + ε)`-nearly regular induced
  subgraph `S* ⊆ W` with `|S*| > q * |W| > (1 - ε) * |W|` and explicit positive minimum degree
  `deg_{G[S*]}(v) > d̄(G[W]) / (1 + ε) > 0` (hence `δ(G[S*]) ≥ 1`).
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

section Regularize

/-- Exact formula for `δ₊` in Lemma 2 Part (a). -/
noncomputable def deltaPlus (η' q' ε₀ : ℝ) (n u : ℕ) : ℝ :=
  ε₀ + ((1 - q') / (2 * q')) * η' * (1 + ε₀) +
  (q' / (2 * (1 - q') * η')) * ε₀ +
  1 / (2 * η' * ((n - u - 1 : ℕ) : ℝ))

/-- Exact formula for `δ₋` in Lemma 2 Part (a). -/
noncomputable def deltaMinus (η' q' w' ε₀ : ℝ) (n u : ℕ) : ℝ :=
  η' * (1 + ε₀) + w' * (1 + ε₀) / 2 - ε₀ +
  η' ^ 2 * (1 + ε₀) / (2 * q' * w') +
  ε₀ / (2 * (1 - q') * w') +
  1 / (2 * w' * ((n - u - 1 : ℕ) : ℝ))

/-- Exact rational parameters of Lemma 2 Part (b) (zero square roots). -/
noncomputable def qParam (ε : ℝ) : ℝ := (3 + ε) / (3 * (1 + ε))
noncomputable def eps0Param (ε : ℝ) : ℝ := 8 * ε ^ 3 / (81 * (1 + ε) ^ 3)
noncomputable def etaParam (ε : ℝ) : ℝ := 2 * ε / (9 * (1 + ε))
noncomputable def wParam (ε : ℝ) : ℝ := 4 * ε / (9 * (1 + ε))
noncomputable def thetaParam (ε : ℝ) : ℝ := 2 * ε / (3 * (1 + ε))

/-! ### Helper lemmas for Lemma 2 Part (a) -/

private lemma degIn_erase_self {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G (S.erase v) v = degIn G S v := by
  unfold degIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hwS⟩, hadj⟩
    exact ⟨hwS, hadj⟩
  · rintro ⟨hwS, hadj⟩
    exact ⟨⟨(G.ne_of_adj hadj).symm, hwS⟩, hadj⟩

private lemma twoEdges_eq_erase_add {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    twoEdges G S = twoEdges G (S.erase v) + 2 * degIn G S v := by
  have h1 := twoEdges_insert (G := G) (S := S.erase v) (v := v) (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, degIn_erase_self] at h1
  exact h1

/-- Iterative low-degree peeling: for any `k : ℕ`, `S₀ : Finset V`, and threshold `τ : ℝ`,
either there exists `S ⊆ S₀` with `S₀.card ≤ S.card + k` whose vertices all have induced
degree `≥ τ`, or we can peel `k + 1` vertices leaving `S ⊆ S₀` of cardinality `S₀.card - (k + 1)`
having lost strictly less than `2 * (k + 1) * τ` from `twoEdges`. -/
private lemma iterative_peeling {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S₀ : Finset V) (τ : ℝ) :
    ∀ k : ℕ,
      (∃ S ⊆ S₀, S₀.card ≤ S.card + k ∧ ∀ v ∈ S, τ ≤ (degIn G S v : ℝ)) ∨
      (∃ S ⊆ S₀, S.card + (k + 1) = S₀.card ∧
        (twoEdges G S₀ : ℝ) < (twoEdges G S : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) * τ) := by
  intro k
  induction k with
  | zero =>
    by_cases hall : ∀ v ∈ S₀, τ ≤ (degIn G S₀ v : ℝ)
    · exact Or.inl ⟨S₀, Finset.Subset.refl _, by omega, hall⟩
    · push Not at hall
      obtain ⟨v, hv, hlt⟩ := hall
      refine Or.inr ⟨S₀.erase v, Finset.erase_subset v S₀, ?_, ?_⟩
      · have := Finset.card_erase_add_one hv; omega
      · have heq : (twoEdges G S₀ : ℝ) = (twoEdges G (S₀.erase v) : ℝ) + 2 * (degIn G S₀ v : ℝ) := by
          exact_mod_cast twoEdges_eq_erase_add G hv
        push_cast
        linarith only [heq, hlt]
  | succ k ih =>
    rcases ih with ⟨S, hSS₀, hcard, hdeg⟩ | ⟨S, hSS₀, hcard, hedge⟩
    · exact Or.inl ⟨S, hSS₀, by omega, hdeg⟩
    · by_cases hall : ∀ v ∈ S, τ ≤ (degIn G S v : ℝ)
      · exact Or.inl ⟨S, hSS₀, by omega, hall⟩
      · push Not at hall
        obtain ⟨v, hv, hlt⟩ := hall
        refine Or.inr ⟨S.erase v, (Finset.erase_subset v S).trans hSS₀, ?_, ?_⟩
        · have := Finset.card_erase_add_one hv; omega
        · have heq : (twoEdges G S : ℝ) = (twoEdges G (S.erase v) : ℝ) + 2 * (degIn G S v : ℝ) := by
            exact_mod_cast twoEdges_eq_erase_add G hv
          have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith only [hedge, heq, hlt]

/-- Pure algebraic core of the retained-`e₁` inequality in Lemma 2 Part (a). -/
private lemma retained_e1_algebra {e1 e2 e3 m η' q' ε₀ invM1 : ℝ}
    (hm : m = e1 + e2 + e3) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hinv : 0 < invM1)
    (havg : e1 + q' * e2 + (q' ^ 2 - q' * (1 - q') * invM1) * e3 ≤
      (q' + (1 - q') * η') ^ 2 * (1 + ε₀) * m) :
    ((1 + q') / q') * e1 + e2 ≤
      (2 * η' * (1 + ε₀) + ((1 - q') / q') * η' ^ 2 * (1 + ε₀) +
        (q' / (1 - q')) * ε₀ + invM1) * m := by
  have h1q : 0 < 1 - q' := by linarith only [hq'1]
  have hq1q : 0 < q' * (1 - q') := mul_pos hq'0 h1q
  have he3_le : e3 ≤ m := by linarith only [hm, he1, he2]
  have hdiff_nonneg : 0 ≤ q' * (1 - q') * invM1 := by positivity
  have hstep : q' * (1 - q') * invM1 * e3 ≤ q' * (1 - q') * invM1 * m :=
    mul_le_mul_of_nonneg_left he3_le hdiff_nonneg
  have hquad : e1 + q' * e2 + q' ^ 2 * e3 ≤
      (q' + (1 - q') * η') ^ 2 * (1 + ε₀) * m + q' * (1 - q') * invM1 * m := by
    have hsplit : e1 + q' * e2 + q' ^ 2 * e3 =
        (e1 + q' * e2 + (q' ^ 2 - q' * (1 - q') * invM1) * e3) +
        q' * (1 - q') * invM1 * e3 := by ring
    linarith only [hsplit, havg, hstep]
  have hLHS : q' * (1 - q') * (((1 + q') / q') * e1 + e2) =
      e1 + q' * e2 + q' ^ 2 * e3 - q' ^ 2 * m := by
    rw [hm]
    field_simp [hq'0.ne']
    ring
  have hRHS : q' * (1 - q') *
      ((2 * η' * (1 + ε₀) + ((1 - q') / q') * η' ^ 2 * (1 + ε₀) +
        (q' / (1 - q')) * ε₀ + invM1) * m) =
      (q' + (1 - q') * η') ^ 2 * (1 + ε₀) * m - q' ^ 2 * m + q' * (1 - q') * invM1 * m := by
    field_simp [hq'0.ne', h1q.ne']
    ring
  have hmul : q' * (1 - q') * (((1 + q') / q') * e1 + e2) ≤
      q' * (1 - q') * ((2 * η' * (1 + ε₀) + ((1 - q') / q') * η' ^ 2 * (1 + ε₀) +
        (q' / (1 - q')) * ε₀ + invM1) * m) := by
    rw [hLHS, hRHS]
    linarith only [hquad]
  exact le_of_mul_le_mul_left hmul hq1q

/-- **Lemma 2 Part (a) (Exact Integer Retained-`e₁` Regularization):**
On any finite vertex set `W` of cardinality `n ≥ 2` with `twoEdges G W > 0` satisfying
`HasDensityCap G W q ε₀`, given integers `u, x, w₀` and `ε > 0` with `δ₊ + (1 + ε) * δ₋ ≤ ε`,
there exists an induced subset `S* ⊆ W` with:
- `|S*| > n - u - w₀ ≥ q * n`,
- `IsNearlyRegular G S* (1 + ε)`,
- `∀ v ∈ S*, (1 - δ₋) * (twoEdges G W / n) ≤ degIn G S* v`,
- `∀ v ∈ S*, ((twoEdges G W / n) / (1 + ε)) < degIn G S* v` and `1 ≤ degIn G S* v`. -/
theorem lemma2a_regularize_exact {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V)
    {q ε₀ ε : ℝ} {u x w₀ : ℕ}
    (hW2 : 2 ≤ W.card) (hE : 0 < twoEdges G W)
    (hq0 : 0 < q) (hε₀ : 0 ≤ ε₀) (hε : 0 < ε)
    (hcap : HasDensityCap G W q ε₀)
    (hu1 : 1 ≤ u) (hu2 : u + 2 ≤ W.card)
    (hx1 : 1 ≤ x) (hx2 : x + 1 ≤ W.card - u)
    (hux : q * (W.card : ℝ) ≤ ((u + x : ℕ) : ℝ))
    (hw1 : 1 ≤ w₀)
    (hrem : q * (W.card : ℝ) ≤ ((W.card - u - w₀ : ℕ) : ℝ))
    (hδ : deltaPlus ((u : ℝ) / (W.card : ℝ)) ((x : ℝ) / ((W.card - u : ℕ) : ℝ)) ε₀ W.card u +
          (1 + ε) * deltaMinus ((u : ℝ) / (W.card : ℝ)) ((x : ℝ) / ((W.card - u : ℕ) : ℝ))
            ((w₀ : ℝ) / (W.card : ℝ)) ε₀ W.card u ≤ ε) :
    ∃ S ⊆ W,
      W.card - u - w₀ < S.card ∧
      q * (W.card : ℝ) ≤ (S.card : ℝ) ∧
      IsNearlyRegular G S (1 + ε) ∧
      (∀ v ∈ S, (1 - deltaMinus ((u : ℝ) / (W.card : ℝ)) ((x : ℝ) / ((W.card - u : ℕ) : ℝ))
        ((w₀ : ℝ) / (W.card : ℝ)) ε₀ W.card u) * ((twoEdges G W : ℝ) / (W.card : ℝ)) ≤
        (degIn G S v : ℝ)) ∧
      (∀ v ∈ S, ((twoEdges G W : ℝ) / (W.card : ℝ)) / (1 + ε) < (degIn G S v : ℝ)) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  set n : ℕ := W.card
  set M : ℕ := n - u
  set η' : ℝ := (u : ℝ) / (n : ℝ)
  set q' : ℝ := (x : ℝ) / (M : ℝ)
  set w' : ℝ := (w₀ : ℝ) / (n : ℝ)
  set δp : ℝ := deltaPlus η' q' ε₀ n u
  set δm : ℝ := deltaMinus η' q' w' ε₀ n u
  have hM2 : 2 ≤ M := by omega
  have hM1_pos_nat : 1 ≤ M - 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast hw1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < ((n - u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - u - 1)
  have hM_cast : (M : ℝ) = (n : ℝ) - (u : ℝ) := by
    simpa [M] using (Nat.cast_sub (R := ℝ) (by omega : u ≤ n))
  have hM1_cast : ((n - u - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    have : n - u - 1 = M - 1 := rfl
    rw [this]
    simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M))
  have hη'_pos : 0 < η' := div_pos hu_pos hn_pos
  have hw'_pos : 0 < w' := div_pos hw_pos hn_pos
  have hq'_pos : 0 < q' := div_pos (by exact_mod_cast hx1) hM_pos
  have hq'_lt1 : q' < 1 := by
    rw [div_lt_one hM_pos]
    exact_mod_cast (by omega : x < M)
  have h1q'_pos : 0 < 1 - q' := by linarith only [hq'_lt1]
  have hrem_pos_nat : 0 < n - u - w₀ := by
    have : (0 : ℝ) < ((n - u - w₀ : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hq0 hn_pos) hrem
    exact_mod_cast this
  have huw_lt_n : u + w₀ < n := by omega
  -- Step 1: Select top-u highest-degree vertices U ⊆ W
  obtain ⟨U, hUW, hUcard, hUmax⟩ := exists_top_subset W (degIn G W) u (by omega)
  set R : Finset V := W \ U
  have hdisjUR : Disjoint U R := Finset.disjoint_sdiff
  have hunionUR : U ∪ R = W := Finset.union_sdiff_of_subset hUW
  have hRcard : R.card = M := by
    rw [Finset.card_sdiff_of_subset hUW, hUcard]
  have hR2 : 2 ≤ R.card := by omega
  have hxR : x ≤ R.card := by omega
  -- Edge counts e1, e2, e3, m
  set m : ℝ := (twoEdges G W : ℝ) / 2
  set e1 : ℝ := (twoEdges G U : ℝ) / 2
  set e2 : ℝ := (crossEdges G U R : ℝ)
  set e3 : ℝ := (twoEdges G R : ℝ) / 2
  set dbar : ℝ := (twoEdges G W : ℝ) / (n : ℝ)
  have hE_real : (0 : ℝ) < (twoEdges G W : ℝ) := by exact_mod_cast hE
  have hm_pos : 0 < m := by dsimp only [m]; linarith only [hE_real]
  have hdbar_pos : 0 < dbar := div_pos hE_real hn_pos
  have he1_nonneg : 0 ≤ e1 := by dsimp only [e1]; positivity
  have he2_nonneg : 0 ≤ e2 := Nat.cast_nonneg _
  have he3_nonneg : 0 ≤ e3 := by dsimp only [e3]; positivity
  have hm_eq : m = e1 + e2 + e3 := by
    have hnat : twoEdges G W = twoEdges G U + twoEdges G R + 2 * crossEdges G U R := by
      rw [← hunionUR, twoEdges_union_disjoint hdisjUR]
    have hreal : (twoEdges G W : ℝ) = (twoEdges G U : ℝ) + (twoEdges G R : ℝ) +
        2 * (crossEdges G U R : ℝ) := by exact_mod_cast hnat
    dsimp only [m, e1, e2, e3]
    linarith only [hreal]
  -- Step 2: Average HasDensityCap over X ∈ R.powersetCard x
  have havg_cap : (∑ X ∈ R.powersetCard x, (twoEdges G (U ∪ X) : ℝ)) / (M.choose x : ℝ) ≤
      (((u + x : ℕ) : ℝ) / (n : ℝ)) ^ 2 * (1 + ε₀) * (twoEdges G W : ℝ) := by
    rw [← hRcard]
    have hchoose_pos : (0 : ℝ) < (R.card.choose x : ℝ) := by
      exact_mod_cast Nat.choose_pos hxR
    rw [div_le_iff₀ hchoose_pos]
    calc ∑ X ∈ R.powersetCard x, (twoEdges G (U ∪ X) : ℝ)
        ≤ ∑ _X ∈ R.powersetCard x,
            (((u + x : ℕ) : ℝ) / (n : ℝ)) ^ 2 * (1 + ε₀) * (twoEdges G W : ℝ) := by
          refine Finset.sum_le_sum fun X hX => ?_
          have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
          have hXcard : X.card = x := (Finset.mem_powersetCard.mp hX).2
          have hUX_disj : Disjoint U X := Disjoint.mono_right hXR hdisjUR
          have hUX_sub : U ∪ X ⊆ W := Finset.union_subset hUW (hXR.trans Finset.sdiff_subset)
          have hUX_card : (U ∪ X).card = u + x := by
            rw [Finset.card_union_of_disjoint hUX_disj, hUcard, hXcard]
          have hcapX := hcap (U ∪ X) hUX_sub (by rw [hUX_card]; exact hux)
          simpa [hUX_card] using hcapX
      _ = (((u + x : ℕ) : ℝ) / (n : ℝ)) ^ 2 * (1 + ε₀) * (twoEdges G W : ℝ) *
            (R.card.choose x : ℝ) := by
          simp [Finset.card_powersetCard, mul_comm]
  have havg_eq := avg_powersetCard_twoEdges_union G hdisjUR hR2 hx1 hxR
  rw [hRcard] at havg_eq
  set invM1 : ℝ := 1 / ((n - u - 1 : ℕ) : ℝ)
  have hinvM1_pos : 0 < invM1 := div_pos one_pos hM1_pos
  have hr2_eq : (x : ℝ) * ((x : ℝ) - 1) / ((M : ℝ) * ((M : ℝ) - 1)) =
      q' ^ 2 - q' * (1 - q') * invM1 := by
    simp only [q', invM1]
    rw [hM1_cast]
    have hM1_ne : (M : ℝ) - 1 ≠ 0 := by linarith only [hM1_pos, hM1_cast]
    field_simp [hM_pos.ne', hM1_ne]
    ring
  have hux_ratio : ((u + x : ℕ) : ℝ) / (n : ℝ) = q' + (1 - q') * η' := by
    push_cast
    simp only [η', q']
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hn_ne, hM_ne]
    rw [hM_cast]
    ring
  have havg_ineq : e1 + q' * e2 + (q' ^ 2 - q' * (1 - q') * invM1) * e3 ≤
      (q' + (1 - q') * η') ^ 2 * (1 + ε₀) * m := by
    have hcomb := havg_eq.symm.trans_le havg_cap
    rw [hr2_eq, hux_ratio] at hcomb
    have h2 : 2 * (e1 + q' * e2 + (q' ^ 2 - q' * (1 - q') * invM1) * e3) =
        (twoEdges G U : ℝ) + 2 * ((x : ℝ) / (M : ℝ)) * (crossEdges G U R : ℝ) +
        (q' ^ 2 - q' * (1 - q') * invM1) * (twoEdges G R : ℝ) := by
      dsimp only [e1, e2, e3, q']; ring
    have h2m : (twoEdges G W : ℝ) = 2 * m := by dsimp only [m]; ring
    rw [h2m] at hcomb
    linarith only [hcomb, h2]
  set Bval : ℝ := 2 * η' * (1 + ε₀) + ((1 - q') / q') * η' ^ 2 * (1 + ε₀) +
      (q' / (1 - q')) * ε₀ + invM1
  have hretained : ((1 + q') / q') * e1 + e2 ≤ Bval * m :=
    retained_e1_algebra hm_eq he1_nonneg he2_nonneg hq'_pos hq'_lt1 hinvM1_pos havg_ineq
  have hBval_eq : Bval = 2 * η' * (1 + δp) := by
    simp only [Bval, invM1, δp, deltaPlus]
    field_simp [hq'_pos.ne', h1q'_pos.ne', hη'_pos.ne', hM1_pos.ne']
    ring
  have hcoeff_ge2 : (2 : ℝ) ≤ (1 + q') / q' := by
    rw [le_div_iff₀ hq'_pos]; linarith only [hq'_lt1]
  have h2e1_e2 : 2 * e1 + e2 ≤ 2 * η' * (1 + δp) * m := by
    have h1 : 2 * e1 ≤ ((1 + q') / q') * e1 := mul_le_mul_of_nonneg_right hcoeff_ge2 he1_nonneg
    rw [← hBval_eq]
    linarith only [h1, hretained]
  have he1_e2 : e1 + e2 ≤ Bval * m := by
    have h1 : 1 * e1 ≤ ((1 + q') / q') * e1 :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoeff_ge2]) he1_nonneg
    linarith only [h1, hretained]
  -- Step 3: Upper bound on degIn G W v for every v ∈ R = W \ U
  have hdeg_upper : ∀ v ∈ R, (degIn G W v : ℝ) ≤ (1 + δp) * dbar := by
    intro v hvR
    have hsumU_eq : (∑ z ∈ U, (degIn G W z : ℝ)) = 2 * e1 + e2 := by
      have hnat : ∑ z ∈ U, degIn G W z = twoEdges G U + crossEdges G U R := by
        rw [← hunionUR, sum_degIn_union_left hdisjUR]
      have hreal : (∑ z ∈ U, (degIn G W z : ℝ)) = (twoEdges G U : ℝ) + (crossEdges G U R : ℝ) := by
        exact_mod_cast hnat
      dsimp only [e1, e2]
      linarith only [hreal]
    have hsumU_ge : (u : ℝ) * (degIn G W v : ℝ) ≤ ∑ z ∈ U, (degIn G W z : ℝ) := by
      have hnat : u * degIn G W v ≤ ∑ z ∈ U, degIn G W z := by
        calc u * degIn G W v
            = ∑ _z ∈ U, degIn G W v := by simp [hUcard]
          _ ≤ ∑ z ∈ U, degIn G W z := Finset.sum_le_sum fun z hz => hUmax z hz v hvR
      exact_mod_cast hnat
    have hu_dbar : 2 * η' * (1 + δp) * m = (u : ℝ) * ((1 + δp) * dbar) := by
      simp only [η', m, dbar]
      field_simp [hn_pos.ne']
    have hmul : (u : ℝ) * (degIn G W v : ℝ) ≤ (u : ℝ) * ((1 + δp) * dbar) := by
      linarith only [hsumU_ge, hsumU_eq, h2e1_e2, hu_dbar]
    exact le_of_mul_le_mul_left hmul hu_pos
  -- Step 4: Iterative low-degree peeling on R with threshold τ = (1 - δm) * dbar
  set τ : ℝ := (1 - δm) * dbar
  have hpeel := iterative_peeling G R τ (w₀ - 1)
  have hw0_eq : (w₀ - 1) + 1 = w₀ := by omega
  rcases hpeel with ⟨S, hSR, hScard_ge, hSdeg_lo⟩ | ⟨S, hSR, hScard_eq, hSedge_lt⟩
  · have hSW : S ⊆ W := hSR.trans Finset.sdiff_subset
    have hS_gt : n - u - w₀ < S.card := by omega
    have hS_ge_qn : q * (n : ℝ) ≤ (S.card : ℝ) := by
      have hlt : ((n - u - w₀ : ℕ) : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_gt
      linarith only [hrem, hlt]
    have hδp_pos : 0 < δp := by
      simp only [δp, deltaPlus]
      have h1 : 0 ≤ ((1 - q') / (2 * q')) * η' * (1 + ε₀) := by positivity
      have h2 : 0 ≤ (q' / (2 * (1 - q') * η')) * ε₀ := by positivity
      have h3 : 0 < 1 / (2 * η' * ((n - u - 1 : ℕ) : ℝ)) := by positivity
      linarith only [hε₀, h1, h2, h3]
    have h1_sub_δm_gt : 1 / (1 + ε) < 1 - δm := by
      have h1ε : 0 < 1 + ε := by linarith only [hε]
      rw [div_lt_iff₀ h1ε]
      have hδ_local : δp + (1 + ε) * δm ≤ ε := hδ
      linarith only [hδ_local, hδp_pos]
    have h1_sub_δm_pos : 0 < 1 - δm := lt_trans (by positivity) h1_sub_δm_gt
    have hτ_pos : 0 < τ := mul_pos h1_sub_δm_pos hdbar_pos
    have hratio : (1 + δp) * dbar ≤ (1 + ε) * τ := by
      have hδ_local : δp + (1 + ε) * δm ≤ ε := hδ
      have h1 : 1 + δp ≤ (1 + ε) * (1 - δm) := by linarith only [hδ_local]
      have h2 := mul_le_mul_of_nonneg_right h1 hdbar_pos.le
      dsimp only [τ]
      linarith only [h2]
    have hSdeg_hi : ∀ v ∈ S, (degIn G S v : ℝ) ≤ (1 + δp) * dbar := by
      intro v hv
      have hmono : (degIn G S v : ℝ) ≤ (degIn G W v : ℝ) := by
        exact_mod_cast degIn_mono hSW v
      exact hmono.trans (hdeg_upper v (hSR hv))
    have hNR : IsNearlyRegular G S (1 + ε) :=
      isNearlyRegular_of_bounds hτ_pos hratio hSdeg_lo hSdeg_hi
    have hdeg_gt_avg : ∀ v ∈ S, dbar / (1 + ε) < (degIn G S v : ℝ) := by
      intro v hv
      have h1 : dbar / (1 + ε) = (1 / (1 + ε)) * dbar := by ring
      have h2 : (1 / (1 + ε)) * dbar < (1 - δm) * dbar :=
        mul_lt_mul_of_pos_right h1_sub_δm_gt hdbar_pos
      exact lt_of_lt_of_le (by linarith only [h1, h2]) (hSdeg_lo v hv)
    have hdeg_pos : ∀ v ∈ S, 1 ≤ degIn G S v := by
      intro v hv
      have hpos : (0 : ℝ) < (degIn G S v : ℝ) := lt_of_lt_of_le hτ_pos (hSdeg_lo v hv)
      have hnat : 0 < degIn G S v := by exact_mod_cast hpos
      omega
    exact ⟨S, hSW, hS_gt, hS_ge_qn, hNR, hSdeg_lo, hdeg_gt_avg, hdeg_pos⟩
  · exfalso
    rw [hw0_eq] at hScard_eq hSedge_lt
    have hSW : S ⊆ W := hSR.trans Finset.sdiff_subset
    have hScard_val : S.card = n - u - w₀ := by omega
    have hScap := hcap S hSW (by rw [hScard_val]; exact hrem)
    have hScard_ratio : (S.card : ℝ) / (n : ℝ) = 1 - η' - w' := by
      rw [hScard_val]
      have hsub1 : ((n - u - w₀ : ℕ) : ℝ) = (n : ℝ) - (u : ℝ) - (w₀ : ℝ) := by
        have h1 : n - u - w₀ = n - (u + w₀) := by omega
        rw [h1, Nat.cast_sub (by omega : u + w₀ ≤ n), Nat.cast_add]
        ring
      rw [hsub1]
      simp only [η', w']
      field_simp [hn_pos.ne']
    rw [hScard_ratio] at hScap
    have htwoR_eq : (twoEdges G R : ℝ) = 2 * (m - (e1 + e2)) := by
      have : (twoEdges G R : ℝ) = 2 * e3 := by dsimp only [e3]; ring
      linarith only [this, hm_eq]
    have h2w : 2 * (w₀ : ℝ) * τ = 4 * w' * (1 - δm) * m := by
      simp only [w', τ, dbar, m]
      field_simp [hn_pos.ne']
      ring
    have h2m : (twoEdges G W : ℝ) = 2 * m := by dsimp only [m]; ring
    rw [h2m] at hScap
    have hstrict : (1 - Bval) * m <
        ((1 - η' - w') ^ 2 * (1 + ε₀) + 2 * w' * (1 - δm)) * m := by
      linarith only [hSedge_lt, htwoR_eq, h2w, hScap, he1_e2]
    have hstrict_div : 1 - Bval < (1 - η' - w') ^ 2 * (1 + ε₀) + 2 * w' * (1 - δm) := by
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right hle hm_pos.le
      linarith only [hstrict, this]
    have hident : (1 - η' - w') ^ 2 * (1 + ε₀) + Bval - 1 + 2 * w' = 2 * w' * δm := by
      simp only [Bval, invM1, δm, deltaMinus]
      field_simp [hq'_pos.ne', h1q'_pos.ne', hw'_pos.ne', hM1_pos.ne']
      ring
    linarith only [hstrict_div, hident]

/-! ### Algebraic 7-term verification for Lemma 2 Part (b) -/

/-- Pure real-algebraic verification of `δ₊ + (1 + ε) * δ₋ ≤ ε` under the floor bounds
of Lemma 2 Part (b), completely isolated from graph context for instant checking. -/
private lemma sharp_delta_bound {ε η' q' w' invM1 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη'_lo : (1 - ε / 20) * etaParam ε ≤ η') (hη'_hi : η' ≤ etaParam ε)
    (hw'_lo : (1 - ε / 40) * wParam ε ≤ w') (hw'_hi : w' ≤ wParam ε)
    (hq'_lo : qParam ε - ε ^ 3 / 200 ≤ q') (hq'_hi : q' ≤ qParam ε)
    (hinv_hi : invM1 ≤ ε ^ 3 / 200) :
    (eps0Param ε + ((1 - q') / (2 * q')) * η' * (1 + eps0Param ε) +
      (q' / (2 * (1 - q') * η')) * eps0Param ε + invM1 / (2 * η')) +
    (1 + ε) * (η' * (1 + eps0Param ε) + w' * (1 + eps0Param ε) / 2 - eps0Param ε +
      η' ^ 2 * (1 + eps0Param ε) / (2 * q' * w') +
      eps0Param ε / (2 * (1 - q') * w') + invM1 / (2 * w')) ≤ ε := by
  set s : ℝ := 1 / (1 + ε)
  set η : ℝ := etaParam ε
  set w : ℝ := wParam ε
  set θ : ℝ := thetaParam ε
  set q : ℝ := qParam ε
  set ε₀ : ℝ := eps0Param ε
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε0]
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by
    simp only [s]; rw [div_le_one h1ε_pos]; linarith only [hε0]
  have hs_ge_half : (1 : ℝ) / 2 ≤ s := by
    simp only [s]; rw [div_le_div_iff₀ (by norm_num) h1ε_pos]; linarith only [hε1]
  have hη_eq : η = 2 * s * ε / 9 := by
    simp only [η, etaParam, s]; field_simp [h1ε_pos.ne']
  have hw_eq : w = 4 * s * ε / 9 := by
    simp only [w, wParam, s]; field_simp [h1ε_pos.ne']
  have hθ_eq : θ = 2 * s * ε / 3 := by
    simp only [θ, thetaParam, s]; field_simp [h1ε_pos.ne']
  have hq_eq : q = 1 - θ := by
    simp only [q, qParam, θ, thetaParam]; field_simp [h1ε_pos.ne']; ring
  have hε₀_eq : ε₀ = 8 * s ^ 3 * ε ^ 3 / 81 := by
    simp only [ε₀, eps0Param, s]; field_simp [h1ε_pos.ne']
  have hq_ge : (2 : ℝ) / 3 ≤ q := by
    simp only [q, qParam]; rw [div_le_div_iff₀ (by norm_num) (by linarith only [hε0])]; linarith only [hε1]
  have hε3_le_ε : ε ^ 3 ≤ ε := by
    have h1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    nlinarith only [hε0, h1]
  have hε3_le1 : ε ^ 3 ≤ 1 := by linarith only [hε3_le_ε, hε1]
  have hε₀_pos : 0 < ε₀ := by rw [hε₀_eq]; positivity
  have hε₀_le : ε₀ ≤ ε / 81 := by
    have hcube : 8 * ε ^ 2 ≤ (1 + ε) ^ 3 := by
      have : (1 + ε) ^ 3 - 8 * ε ^ 2 = (1 - ε) * (1 + 4 * ε - ε ^ 2) := by ring
      have h1 : 0 ≤ 1 - ε := by linarith only [hε1]
      have h2 : 0 ≤ 1 + 4 * ε - ε ^ 2 := by nlinarith only [hε0, hε1]
      nlinarith only [this, h1, h2]
    have h1ε3_pos : 0 < (1 + ε) ^ 3 := by positivity
    simp only [ε₀, eps0Param]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε0, hcube]
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hw_pos : 0 < w := by rw [hw_eq]; positivity
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hη'_pos : 0 < η' := by
    have : 0 < (1 - ε / 20) * η := mul_pos (by linarith only [hε1]) hη_pos
    linarith only [this, hη'_lo]
  have hw'_pos : 0 < w' := by
    have : 0 < (1 - ε / 40) * w := mul_pos (by linarith only [hε1]) hw_pos
    linarith only [this, hw'_lo]
  have hq'_pos : 0 < q' := by linarith only [hq_ge, hq'_lo, hε3_le1]
  have h1q'_ge : θ ≤ 1 - q' := by linarith only [hq_eq, hq'_hi]
  have h1q'_le : 1 - q' ≤ θ + ε ^ 3 / 200 := by linarith only [hq_eq, hq'_lo]
  have h1q'_pos : 0 < 1 - q' := lt_of_lt_of_le hθ_pos h1q'_ge
  -- Term 1 ≤ ε^2 / 12
  have hT1 : ((1 - q') / (2 * q')) * η' * (1 + ε₀) ≤ ε ^ 2 / 12 := by
    have hq'_ratio : (397 : ℝ) / 400 * q ≤ q' := by linarith only [hq'_lo, hq_ge, hε3_le1]
    have hs_le_q : s ≤ q := by
      simp only [s, q, qParam]
      rw [div_le_div_iff₀ h1ε_pos (by linarith only [hε0])]
      nlinarith only [hε0]
    have hsq : s / q' ≤ 400 / 397 := by
      rw [div_le_iff₀ hq'_pos]; linarith only [hs_le_q, hq'_ratio]
    have h1q_bound : 1 - q' ≤ (2 / 3 + 1 / 200) * ε := by
      have hθ_le : θ ≤ 2 / 3 * ε := by
        rw [hθ_eq]; nlinarith only [hs_le1, hε0]
      linarith only [h1q'_le, hθ_le, hε3_le_ε]
    have hnum : ((1 - q') / (2 * q')) * η' * (1 + ε₀) ≤
        ((2 / 3 + 1 / 200) * ε) / (2 * q') * (2 * s * ε / 9) * (82 / 81) := by
      have h1 : (1 - q') / (2 * q') ≤ ((2 / 3 + 1 / 200) * ε) / (2 * q') :=
        div_le_div_of_nonneg_right h1q_bound (by positivity)
      have h2 : η' ≤ 2 * s * ε / 9 := by linarith only [hη'_hi, hη_eq]
      have h3 : 1 + ε₀ ≤ 82 / 81 := by linarith only [hε₀_le, hε1]
      have h12 : ((1 - q') / (2 * q')) * η' ≤
          (((2 / 3 + 1 / 200) * ε) / (2 * q')) * (2 * s * ε / 9) :=
        mul_le_mul h1 h2 hη'_pos.le (by positivity)
      exact mul_le_mul h12 h3 (by positivity) (by positivity)
    have hrw : (((2 / 3 + 1 / 200) * ε) / (2 * q')) * (2 * s * ε / 9) * (82 / 81) =
        (s / q') * ((2 / 3 + 1 / 200) / 9 * (82 / 81) * ε ^ 2) := by ring
    rw [hrw] at hnum
    have hstep : (s / q') * ((2 / 3 + 1 / 200) / 9 * (82 / 81) * ε ^ 2) ≤
        (400 / 397) * ((2 / 3 + 1 / 200) / 9 * (82 / 81) * ε ^ 2) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have hfin : (400 / 397 : ℝ) * ((2 / 3 + 1 / 200) / 9 * (82 / 81)) ≤ 1 / 12 := by norm_num
    have hfin2 := mul_le_mul_of_nonneg_right hfin (sq_nonneg ε)
    linarith only [hnum, hstep, hfin2]
  -- Term 2 ≤ (1/3 - ε/5) * ε
  have hT2 : (q' / (2 * (1 - q') * η')) * ε₀ ≤ (1 / 3 - ε / 5) * ε := by
    have hη_lo_pos : 0 < (1 - ε / 20) * η := mul_pos (by linarith only [hε1]) hη_pos
    have hden_ge : 2 * θ * ((1 - ε / 20) * η) ≤ 2 * (1 - q') * η' :=
      mul_le_mul (by linarith only [h1q'_ge]) hη'_lo hη_lo_pos.le (by positivity)
    have hstep1 : (q' / (2 * (1 - q') * η')) * ε₀ ≤ (q / (2 * θ * ((1 - ε / 20) * η))) * ε₀ :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ (by linarith only [hq_ge]) hq'_hi (by positivity) hden_ge) hε₀_pos.le
    have hsimp : (q / (2 * θ * ((1 - ε / 20) * η))) * ε₀ =
        ((3 + ε) / (9 * (1 + ε) ^ 2 * (1 - ε / 20))) * ε := by
      simp only [q, qParam, θ, thetaParam, η, etaParam, ε₀, eps0Param]
      have h20 : 1 - ε / 20 ≠ 0 := by linarith only [hε1]
      field_simp [h1ε_pos.ne', hε0.ne', h20]
      ring
    rw [hsimp] at hstep1
    have hpoly : (3 + ε) / (9 * (1 + ε) ^ 2 * (1 - ε / 20)) ≤ 1 / 3 - ε / 5 := by
      have hd_pos : 0 < 9 * (1 + ε) ^ 2 * (1 - ε / 20) :=
        mul_pos (by positivity) (by linarith only [hε1])
      rw [div_le_iff₀ hd_pos]
      have hdiff : (1 / 3 - ε / 5) * (9 * (1 + ε) ^ 2 * (1 - ε / 20)) - (3 + ε) =
          ε * (305 - 81 * ε - 177 * ε ^ 2 + 9 * ε ^ 3) / 100 := by ring
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      have hε3_nn : 0 ≤ ε ^ 3 := by positivity
      have hpos_inner : 0 ≤ 305 - 81 * ε - 177 * ε ^ 2 + 9 * ε ^ 3 := by
        linarith only [hε1, hε2, hε3_nn]
      have hprod : 0 ≤ ε * (305 - 81 * ε - 177 * ε ^ 2 + 9 * ε ^ 3) / 100 :=
        div_nonneg (mul_nonneg hε0.le hpos_inner) (by norm_num)
      linarith only [hdiff, hprod]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hpoly hε0.le)
  -- Term 3 ≤ ε^2 / 40
  have hT3 : invM1 / (2 * η') ≤ ε ^ 2 / 40 := by
    have hη'_num : (19 : ℝ) / 180 * ε ≤ η' := by
      have h1 : (19 : ℝ) / 20 ≤ 1 - ε / 20 := by linarith only [hε1]
      have h2 : (1 : ℝ) / 9 * ε ≤ η := by
        rw [hη_eq]; nlinarith only [hs_ge_half, hε0]
      have h3 : (19 : ℝ) / 20 * ((1 : ℝ) / 9 * ε) ≤ (1 - ε / 20) * η :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [h3, hη'_lo]
    have h1 : invM1 / (2 * η') ≤ (ε ^ 3 / 200) / (2 * ((19 : ℝ) / 180 * ε)) :=
      div_le_div₀ (by positivity) hinv_hi (by positivity) (by linarith only [hη'_num])
    have h2 : (ε ^ 3 / 200) / (2 * ((19 : ℝ) / 180 * ε)) = (9 / 380) * ε ^ 2 := by
      field_simp [hε0.ne']; ring
    have h3 : (9 / 380 : ℝ) * ε ^ 2 ≤ ε ^ 2 / 40 := by
      have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      linarith only [this]
    linarith only [h1, h2, h3]
  -- Term 4 ≤ (4/9 + ε/150) * ε
  have hT4 : (1 + ε) * (η' + w' / 2) * (1 + ε₀) ≤ (4 / 9 + ε / 150) * ε := by
    have hsum : (1 + ε) * (η' + w' / 2) ≤ 4 / 9 * ε := by
      have h1 : η' + w' / 2 ≤ η + w / 2 := by linarith only [hη'_hi, hw'_hi]
      have h2 : (1 + ε) * (η + w / 2) = 4 / 9 * ε := by
        simp only [η, etaParam, w, wParam]; field_simp [h1ε_pos.ne']; ring
      have h3 := mul_le_mul_of_nonneg_left h1 h1ε_pos.le
      linarith only [h2, h3]
    have h4 : (1 + ε) * (η' + w' / 2) * (1 + ε₀) ≤ (4 / 9 * ε) * (1 + ε / 81) :=
      mul_le_mul hsum (by linarith only [hε₀_le]) (by positivity) (by positivity)
    have h5 : (4 / 9 * ε) * (1 + ε / 81) ≤ (4 / 9 + ε / 150) * ε := by
      have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      have hdiff : (4 / 9 + ε / 150) * ε - (4 / 9 * ε) * (1 + ε / 81) =
          (43 / 36450) * ε ^ 2 := by ring
      linarith only [hdiff, this]
    linarith only [h4, h5]
  -- Term 5 ≤ (1/18 + 9*ε/200) * ε
  have hT5 : (1 + ε) * η' ^ 2 * (1 + ε₀) / (2 * q' * w') ≤ (1 / 18 + 9 * ε / 200) * ε := by
    have hsq : η' ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hη'_pos.le hη'_hi 2
    have hnum_le : (1 + ε) * η' ^ 2 * (1 + ε₀) ≤ (1 + ε) * η ^ 2 * (1 + ε / 81) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq h1ε_pos.le) (by linarith only [hε₀_le])
        (by positivity) (by positivity)
    have hq'_lo2 : q - ε / 200 ≤ q' := by linarith only [hq'_lo, hε3_le_ε]
    have hq'_lo2_pos : 0 < q - ε / 200 := by linarith only [hq_ge, hε1]
    have hw_lo_pos : 0 < (1 - ε / 40) * w := mul_pos (by linarith only [hε1]) hw_pos
    have hden_ge : 2 * (q - ε / 200) * ((1 - ε / 40) * w) ≤ 2 * q' * w' :=
      mul_le_mul (by linarith only [hq'_lo2]) hw'_lo hw_lo_pos.le (by positivity)
    have hstep1 : (1 + ε) * η' ^ 2 * (1 + ε₀) / (2 * q' * w') ≤
        (1 + ε) * η ^ 2 * (1 + ε / 81) / (2 * (q - ε / 200) * ((1 - ε / 40) * w)) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hsimp : (1 + ε) * η ^ 2 * (1 + ε / 81) / (2 * (q - ε / 200) * ((1 - ε / 40) * w)) =
        (1 / 18 * (1 + ε / 81) / ((q - ε / 200) * (1 - ε / 40))) * ε := by
      simp only [η, etaParam, w, wParam]
      have hqne : q - ε / 200 ≠ 0 := hq'_lo2_pos.ne'
      have h40ne : 1 - ε / 40 ≠ 0 := by linarith only [hε1]
      field_simp [h1ε_pos.ne', hε0.ne', hqne, h40ne]
      ring
    rw [hsimp] at hstep1
    have hpoly : 1 / 18 * (1 + ε / 81) / ((q - ε / 200) * (1 - ε / 40)) ≤ 1 / 18 + 9 * ε / 200 := by
      rw [div_le_iff₀ (mul_pos hq'_lo2_pos (by linarith only [hε1]))]
      have h3pos : 0 < 3 * (1 + ε) := by linarith only [hε0]
      suffices hmul : 3 * (1 + ε) * (1 / 18 * (1 + ε / 81)) ≤
          3 * (1 + ε) * ((1 / 18 + 9 * ε / 200) * ((q - ε / 200) * (1 - ε / 40))) by
        exact le_of_mul_le_mul_left hmul h3pos
      have hRHS_eq : 3 * (1 + ε) * ((1 / 18 + 9 * ε / 200) * ((q - ε / 200) * (1 - ε / 40))) =
          (1 / 18 + 9 * ε / 200) * ((3 + ε) - 3 * (1 + ε) * ε / 200) * (1 - ε / 40) := by
        simp only [q, qParam]
        field_simp [h1ε_pos.ne']
      rw [hRHS_eq]
      -- Exact polynomial decomposition of RHS - LHS:
      have hdiff : (1 / 18 + 9 * ε / 200) * ((3 + ε) - 3 * (1 + ε) * ε / 200) * (1 - ε / 40) -
          3 * (1 + ε) * (1 / 18 * (1 + ε / 81)) =
          ε * (409 / 24300 + (713273 / 19440000 - 8459 / 4800000 * ε) * ε +
            27 / 1600000 * ε ^ 3) := by ring
      have hmid : 0 ≤ 713273 / 19440000 - 8459 / 4800000 * ε := by linarith only [hε1]
      have hinner : 0 ≤ 409 / 24300 + (713273 / 19440000 - 8459 / 4800000 * ε) * ε +
          27 / 1600000 * ε ^ 3 := by
        have h1 : 0 ≤ (713273 / 19440000 - 8459 / 4800000 * ε) * ε := mul_nonneg hmid hε0.le
        have h2 : 0 ≤ 27 / 1600000 * ε ^ 3 := by positivity
        linarith only [h1, h2]
      have hprod : 0 ≤ ε * (409 / 24300 + (713273 / 19440000 - 8459 / 4800000 * ε) * ε +
          27 / 1600000 * ε ^ 3) := mul_nonneg hε0.le hinner
      linarith only [hdiff, hprod]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hpoly hε0.le)
  -- Term 6 ≤ (1/6 + ε/100) * ε
  have hT6 : (1 + ε) * ε₀ / (2 * (1 - q') * w') ≤ (1 / 6 + ε / 100) * ε := by
    have hw_lo_pos : 0 < (1 - ε / 40) * w := mul_pos (by linarith only [hε1]) hw_pos
    have hden_ge : 2 * θ * ((1 - ε / 40) * w) ≤ 2 * (1 - q') * w' :=
      mul_le_mul (by linarith only [h1q'_ge]) hw'_lo hw_lo_pos.le (by positivity)
    have hstep1 : (1 + ε) * ε₀ / (2 * (1 - q') * w') ≤
        (1 + ε) * ε₀ / (2 * θ * ((1 - ε / 40) * w)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have hsimp : (1 + ε) * ε₀ / (2 * θ * ((1 - ε / 40) * w)) =
        (1 / 6 / (1 - ε / 40)) * ε := by
      simp only [ε₀, eps0Param, θ, thetaParam, w, wParam]
      have h40 : 1 - ε / 40 ≠ 0 := by linarith only [hε1]
      field_simp [h1ε_pos.ne', hε0.ne', h40]
      ring
    rw [hsimp] at hstep1
    have hpoly : 1 / 6 / (1 - ε / 40) ≤ 1 / 6 + ε / 100 := by
      rw [div_le_iff₀ (by linarith only [hε1])]
      have hdiff : (1 / 6 + ε / 100) * (1 - ε / 40) - 1 / 6 =
          ε * (7 / 1200 - ε / 4000) := by ring
      have hpos : 0 ≤ ε * (7 / 1200 - ε / 4000) :=
        mul_nonneg hε0.le (by linarith only [hε1])
      linarith only [hdiff, hpos]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hpoly hε0.le)
  -- Term 7 ≤ ε^2 / 40
  have hT7 : (1 + ε) * (invM1 / (2 * w')) ≤ ε ^ 2 / 40 := by
    have hw'_num : (13 : ℝ) / 30 * s * ε ≤ w' := by
      have h1 : (39 : ℝ) / 40 ≤ 1 - ε / 40 := by linarith only [hε1]
      have h2 : (39 : ℝ) / 40 * w ≤ (1 - ε / 40) * w :=
        mul_le_mul_of_nonneg_right h1 hw_pos.le
      have h3 : (39 : ℝ) / 40 * w = 13 / 30 * s * ε := by rw [hw_eq]; ring
      linarith only [h2, h3, hw'_lo]
    have hstep1 : invM1 / (2 * w') ≤ (ε ^ 3 / 200) / (2 * (13 / 30 * s * ε)) :=
      div_le_div₀ (by positivity) hinv_hi (by positivity) (by linarith only [hw'_num])
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 h1ε_pos.le
    have hsimp : (1 + ε) * ((ε ^ 3 / 200) / (2 * (13 / 30 * s * ε))) =
        3 / 520 * (1 + ε) ^ 2 * ε ^ 2 := by
      simp only [s]; field_simp [h1ε_pos.ne', hε0.ne']; ring
    rw [hsimp] at hstep2
    have h1ε2 : (1 + ε) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
    have hfin : 3 / 520 * (1 + ε) ^ 2 * ε ^ 2 ≤ 3 / 520 * 4 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h1ε2]) (sq_nonneg ε)
    have hfin2 : 3 / 520 * 4 * ε ^ 2 ≤ ε ^ 2 / 40 := by
      have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      linarith only [this]
    linarith only [hstep2, hfin, hfin2]
  -- Combine all 7 terms + exact ε₀ cancellation: ε₀ - (1 + ε) * ε₀ = - ε * ε₀ ≤ 0
  have hexpand :
      (ε₀ + ((1 - q') / (2 * q')) * η' * (1 + ε₀) +
        (q' / (2 * (1 - q') * η')) * ε₀ + invM1 / (2 * η')) +
      (1 + ε) * (η' * (1 + ε₀) + w' * (1 + ε₀) / 2 - ε₀ +
        η' ^ 2 * (1 + ε₀) / (2 * q' * w') +
        ε₀ / (2 * (1 - q') * w') + invM1 / (2 * w')) =
      (- ε * ε₀) +
      ((1 - q') / (2 * q')) * η' * (1 + ε₀) +
      (q' / (2 * (1 - q') * η')) * ε₀ +
      invM1 / (2 * η') +
      (1 + ε) * (η' + w' / 2) * (1 + ε₀) +
      (1 + ε) * η' ^ 2 * (1 + ε₀) / (2 * q' * w') +
      (1 + ε) * ε₀ / (2 * (1 - q') * w') +
      (1 + ε) * (invM1 / (2 * w')) := by ring
  have hneg : -ε * ε₀ ≤ 0 := by nlinarith only [hε0, hε₀_pos]
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  -- Sum of 7 upper bounds = ε - ε^2 / 200 ≤ ε
  have hsum_rhs :
      ε ^ 2 / 12 + (1 / 3 - ε / 5) * ε + ε ^ 2 / 40 + (4 / 9 + ε / 150) * ε +
      (1 / 18 + 9 * ε / 200) * ε + (1 / 6 + ε / 100) * ε + ε ^ 2 / 40 =
      ε - ε ^ 2 / 200 := by ring
  linarith only [hexpand, hneg, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hsum_rhs, hsq]

/-! ### Lemma 2 Part (b): Zero-Sqrt Rational Instantiation for ALL `ε ∈ (0, 1]` -/

/-- **Lemma 2 Part (b) (Zero-Sqrt Sharp Regularization):**
For every `ε ∈ (0, 1]`, if `W` satisfies `HasDensityCap G W (qParam ε) (eps0Param ε)`,
`twoEdges G W > 0`, and `|W| ≥ 240 / ε^3`, then there exists `S* ⊆ W` with:
- `(qParam ε) * |W| < |S*|` (and hence `(1 - ε) * |W| < |S*|`),
- `IsNearlyRegular G S* (1 + ε)`,
- `∀ v ∈ S*, ((twoEdges G W : ℝ) / (W.card : ℝ)) / (1 + ε) < (degIn G S* v : ℝ)`
  and `1 ≤ degIn G S* v`. -/
theorem lemma2b_regularize_sharp {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hE : 0 < twoEdges G W)
    (hn : 240 / ε ^ 3 ≤ (W.card : ℝ))
    (hcap : HasDensityCap G W (qParam ε) (eps0Param ε)) :
    ∃ S ⊆ W,
      qParam ε * (W.card : ℝ) < (S.card : ℝ) ∧
      (1 - ε) * (W.card : ℝ) < (S.card : ℝ) ∧
      IsNearlyRegular G S (1 + ε) ∧
      (∀ v ∈ S, ((twoEdges G W : ℝ) / (W.card : ℝ)) / (1 + ε) < (degIn G S v : ℝ)) ∧
      (∀ v ∈ S, 1 ≤ degIn G S v) := by
  set n : ℕ := W.card
  set s : ℝ := 1 / (1 + ε)
  set η : ℝ := etaParam ε
  set w : ℝ := wParam ε
  set θ : ℝ := thetaParam ε
  set q : ℝ := qParam ε
  set ε₀ : ℝ := eps0Param ε
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε0]
  have hs_pos : 0 < s := by positivity
  have hs_ge_half : (1 : ℝ) / 2 ≤ s := by
    simp only [s]; rw [div_le_div_iff₀ (by norm_num) h1ε_pos]; linarith only [hε1]
  have hη_eq : η = 2 * s * ε / 9 := by
    simp only [η, etaParam, s]; field_simp [h1ε_pos.ne']
  have hw_eq : w = 4 * s * ε / 9 := by
    simp only [w, wParam, s]; field_simp [h1ε_pos.ne']
  have hθ_eq : θ = 2 * s * ε / 3 := by
    simp only [θ, thetaParam, s]; field_simp [h1ε_pos.ne']
  have hq_eq : q = 1 - θ := by
    simp only [q, qParam, θ, thetaParam]; field_simp [h1ε_pos.ne']; ring
  have hq_ge : (2 : ℝ) / 3 ≤ q := by
    simp only [q, qParam]; rw [div_le_div_iff₀ (by norm_num) (by linarith only [hε0])]; linarith only [hε1]
  have hε₀_pos : 0 < ε₀ := by simp only [ε₀, eps0Param]; positivity
  have hε3_pos : 0 < ε ^ 3 := by positivity
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hn_ge_240 : (240 : ℝ) ≤ (n : ℝ) := by
    have h1 : (240 : ℝ) ≤ 240 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
    linarith only [h1, hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge_240]
  have hW2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_240]
    exact_mod_cast this
  -- Choose integer parameters u, w₀, x
  set u : ℕ := Nat.floor (η * (n : ℝ))
  set w₀ : ℕ := Nat.floor (w * (n : ℝ))
  set x : ℕ := Nat.floor (q * ((n - u : ℕ) : ℝ))
  -- Floor bounds for u
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hw_pos : 0 < w := by rw [hw_eq]; positivity
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hηn_ge : 80 / (3 * ε ^ 2) ≤ η * (n : ℝ) := by
    have hη_ge : ε / 9 ≤ η := by rw [hη_eq]; nlinarith only [hs_ge_half, hε0]
    have h1 : (ε / 9) * (240 / ε ^ 3) ≤ η * (n : ℝ) :=
      mul_le_mul hη_ge hn (by positivity) hη_pos.le
    have h2 : (ε / 9) * (240 / ε ^ 3) = 80 / (3 * ε ^ 2) := by
      field_simp [hε0.ne']; ring
    linarith only [h1, h2]
  have hu_le : (u : ℝ) ≤ η * (n : ℝ) := Nat.floor_le (mul_nonneg hη_pos.le hn_pos.le)
  have hu_gt : η * (n : ℝ) - 1 < (u : ℝ) := Nat.sub_one_lt_floor _
  have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hu_ge_25 : 25 / ε ^ 2 ≤ (u : ℝ) := by
    have h1 : (1 : ℝ) ≤ 5 / (3 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ε ^ 2)]; linarith only [hε2_le1]
    have h2 : 80 / (3 * ε ^ 2) = 25 / ε ^ 2 + 5 / (3 * ε ^ 2) := by ring
    linarith only [hηn_ge, hu_gt, h1, h2]
  have hu_ge_25_num : (25 : ℝ) ≤ (u : ℝ) := by
    have : (25 : ℝ) ≤ 25 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]; linarith only [hε2_le1]
    linarith only [this, hu_ge_25]
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith only [hu_ge_25_num]
    exact_mod_cast this
  have hsε_le : s * ε ≤ 1 / 2 := by
    simp only [s]; rw [one_div_mul_eq_div, div_le_iff₀ h1ε_pos]; linarith only [hε1]
  have hη_le : η ≤ 1 / 9 := by rw [hη_eq]; linarith only [hsε_le]
  have hu_le_ninth : (u : ℝ) ≤ (n : ℝ) / 9 := by
    have := mul_le_mul_of_nonneg_right hη_le hn_pos.le
    linarith only [hu_le, this]
  have hu2 : u + 2 ≤ n := by
    have : ((u + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith only [hu_le_ninth, hn_ge_240]
    exact_mod_cast this
  -- Floor bounds for w₀
  have hwn_eq : w * (n : ℝ) = 2 * (η * (n : ℝ)) := by rw [hw_eq, hη_eq]; ring
  have hw_le : (w₀ : ℝ) ≤ w * (n : ℝ) := Nat.floor_le (mul_nonneg hw_pos.le hn_pos.le)
  have hw_gt : w * (n : ℝ) - 1 < (w₀ : ℝ) := Nat.sub_one_lt_floor _
  have hw1 : 1 ≤ w₀ := by
    have : (1 : ℝ) ≤ (w₀ : ℝ) := by linarith only [hw_gt, hwn_eq, hu_le, hu_ge_25_num]
    exact_mod_cast this
  -- Check n - u - w₀ ≥ q * n
  have hθ_sum : η + w = θ := by rw [hη_eq, hw_eq, hθ_eq]; ring
  have hθ_le : θ ≤ 1 / 3 := by rw [hθ_eq]; linarith only [hsε_le]
  have huw_le : (u : ℝ) + (w₀ : ℝ) ≤ θ * (n : ℝ) := by
    have h1 : (u : ℝ) + (w₀ : ℝ) ≤ (η + w) * (n : ℝ) := by linarith only [hu_le, hw_le]
    rwa [hθ_sum] at h1
  have huw_le_nat : u + w₀ ≤ n := by
    have h1 : θ * (n : ℝ) ≤ (n : ℝ) / 3 := by
      have := mul_le_mul_of_nonneg_right hθ_le hn_pos.le; linarith only [this]
    have : ((u + w₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith only [huw_le, h1, hn_pos]
    exact_mod_cast this
  have hrem : q * (n : ℝ) ≤ ((n - u - w₀ : ℕ) : ℝ) := by
    have hcast : ((n - u - w₀ : ℕ) : ℝ) = (n : ℝ) - (u : ℝ) - (w₀ : ℝ) := by
      have h1 : n - u - w₀ = n - (u + w₀) := by omega
      rw [h1, Nat.cast_sub huw_le_nat, Nat.cast_add]; ring
    rw [hcast, hq_eq]
    linarith only [huw_le]
  -- Bounds on M = n - u and x = ⌊q * M⌋
  set M : ℕ := n - u
  have hM_cast : (M : ℝ) = (n : ℝ) - (u : ℝ) := by
    simpa [M] using (Nat.cast_sub (R := ℝ) (by omega : u ≤ n))
  have hM_ge : (8 : ℝ) / 9 * (n : ℝ) ≤ (M : ℝ) := by linarith only [hM_cast, hu_le_ninth]
  have hM_ge_213 : 213 / ε ^ 3 ≤ (M : ℝ) := by
    have h1 : (8 : ℝ) / 9 * (240 / ε ^ 3) ≤ (8 : ℝ) / 9 * (n : ℝ) := by linarith only [hn]
    have h2 : 213 / ε ^ 3 ≤ (8 : ℝ) / 9 * (240 / ε ^ 3) := by
      have : (8 : ℝ) / 9 * (240 / ε ^ 3) - 213 / ε ^ 3 = 1 / (3 * ε ^ 3) := by ring
      have hpos : 0 ≤ 1 / (3 * ε ^ 3) := by positivity
      linarith only [this, hpos]
    linarith only [hM_ge, h1, h2]
  have hM_ge_213_num : (213 : ℝ) ≤ (M : ℝ) := by
    have : (213 : ℝ) ≤ 213 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
    linarith only [this, hM_ge_213]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge_213_num]
  have hM1_cast : ((n - u - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    have : n - u - 1 = M - 1 := rfl
    rw [this]; simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M))
  have hM1_ge : 200 / ε ^ 3 ≤ ((n - u - 1 : ℕ) : ℝ) := by
    rw [hM1_cast]
    have h1 : (1 : ℝ) ≤ 13 / ε ^ 3 := by rw [le_div_iff₀ hε3_pos]; linarith only [hε3_le1]
    have h2 : 213 / ε ^ 3 = 200 / ε ^ 3 + 13 / ε ^ 3 := by ring
    linarith only [hM_ge_213, h1, h2]
  have hM1_pos : (0 : ℝ) < ((n - u - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < 200 / ε ^ 3 := by positivity
    linarith only [this, hM1_ge]
  have hM1_inv : 1 / ((n - u - 1 : ℕ) : ℝ) ≤ ε ^ 3 / 200 := by
    rw [div_le_div_iff₀ hM1_pos (by norm_num)]
    have := (div_le_iff₀ hε3_pos).mp hM1_ge
    linarith only [this]
  have hx_le : (x : ℝ) ≤ q * (M : ℝ) := Nat.floor_le (mul_nonneg (by linarith only [hq_ge]) hM_pos.le)
  have hx_gt : q * (M : ℝ) - 1 < (x : ℝ) := Nat.sub_one_lt_floor _
  have hx1 : 1 ≤ x := by
    have h1 : (2 : ℝ) / 3 * 213 ≤ q * (M : ℝ) :=
      mul_le_mul hq_ge hM_ge_213_num (by positivity) (by linarith only [hq_ge])
    have : (1 : ℝ) ≤ (x : ℝ) := by linarith only [h1, hx_gt]
    exact_mod_cast this
  have hθ_ge : ε / 3 ≤ θ := by rw [hθ_eq]; nlinarith only [hs_ge_half, hε0]
  have hθM_ge : (1 : ℝ) ≤ θ * (M : ℝ) := by
    have h1 : (ε / 3) * (213 / ε ^ 3) ≤ θ * (M : ℝ) :=
      mul_le_mul hθ_ge hM_ge_213 (by positivity) hθ_pos.le
    have h2 : (ε / 3) * (213 / ε ^ 3) = 71 / ε ^ 2 := by field_simp [hε0.ne']; ring
    have h3 : (1 : ℝ) ≤ 71 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]; linarith only [hε2_le1]
    linarith only [h1, h2, h3]
  have hx2 : x + 1 ≤ M := by
    have : ((x + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      have hqM : q * (M : ℝ) = (M : ℝ) - θ * (M : ℝ) := by rw [hq_eq]; ring
      linarith only [hx_le, hqM, hθM_ge]
    exact_mod_cast this
  have hux : q * (n : ℝ) ≤ ((u + x : ℕ) : ℝ) := by
    push_cast
    have hθu_ge : (1 : ℝ) ≤ θ * (u : ℝ) := by
      have h1 : (ε / 3) * (25 / ε ^ 2) ≤ θ * (u : ℝ) :=
        mul_le_mul hθ_ge hu_ge_25 (by positivity) hθ_pos.le
      have h2 : (ε / 3) * (25 / ε ^ 2) = 25 / (3 * ε) := by field_simp [hε0.ne']
      have h3 : (1 : ℝ) ≤ 25 / (3 * ε) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ε)]; linarith only [hε1]
      linarith only [h1, h2, h3]
    have hcalc : (u : ℝ) + (q * (M : ℝ) - 1) = q * (n : ℝ) + θ * (u : ℝ) - 1 := by
      rw [hM_cast, hq_eq]; ring
    linarith only [hx_gt, hcalc, hθu_ge]
  -- Ratio bounds for sharp_delta_bound
  set η' : ℝ := (u : ℝ) / (n : ℝ)
  set q' : ℝ := (x : ℝ) / (M : ℝ)
  set w' : ℝ := (w₀ : ℝ) / (n : ℝ)
  have hη'_hi : η' ≤ η := (div_le_iff₀ hn_pos).mpr hu_le
  have hw'_hi : w' ≤ w := (div_le_iff₀ hn_pos).mpr hw_le
  have hq'_hi : q' ≤ q := (div_le_iff₀ hM_pos).mpr hx_le
  have hη'_lo : (1 - ε / 20) * η ≤ η' := by
    have h1 : (ε / 20) * (80 / (3 * ε ^ 2)) ≤ (ε / 20) * (η * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hηn_ge (by positivity)
    have h2 : (ε / 20) * (80 / (3 * ε ^ 2)) = 4 / (3 * ε) := by field_simp [hε0.ne']; ring
    have h3 : (1 : ℝ) ≤ 4 / (3 * ε) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ε)]; linarith only [hε1]
    rw [le_div_iff₀ hn_pos]
    have h4 : (1 - ε / 20) * η * (n : ℝ) = η * (n : ℝ) - (ε / 20) * (η * (n : ℝ)) := by ring
    linarith only [h1, h2, h3, h4, hu_gt]
  have hw'_lo : (1 - ε / 40) * w ≤ w' := by
    have h1 : (ε / 40) * (2 * (80 / (3 * ε ^ 2))) ≤ (ε / 40) * (w * (n : ℝ)) := by
      rw [hwn_eq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hηn_ge]) (by positivity)
    have h2 : (ε / 40) * (2 * (80 / (3 * ε ^ 2))) = 4 / (3 * ε) := by field_simp [hε0.ne']; ring
    have h3 : (1 : ℝ) ≤ 4 / (3 * ε) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ε)]; linarith only [hε1]
    rw [le_div_iff₀ hn_pos]
    have h4 : (1 - ε / 40) * w * (n : ℝ) = w * (n : ℝ) - (ε / 40) * (w * (n : ℝ)) := by ring
    linarith only [h1, h2, h3, h4, hw_gt]
  have h1M_le : 1 / (M : ℝ) ≤ ε ^ 3 / 200 := by
    have hle : ((n - u - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by rw [hM1_cast]; linarith
    exact (one_div_le_one_div_of_le hM1_pos hle).trans hM1_inv
  have hq'_lo : q - ε ^ 3 / 200 ≤ q' := by
    have h1 : q - 1 / (M : ℝ) < q' := by
      simp only [q']
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]
      linarith only [hx_gt]
    linarith only [h1, h1M_le]
  have hδ : deltaPlus η' q' ε₀ n u + (1 + ε) * deltaMinus η' q' w' ε₀ n u ≤ ε := by
    have hcore := sharp_delta_bound hε0 hε1 hη'_lo hη'_hi hw'_lo hw'_hi hq'_lo hq'_hi hM1_inv
    have hrewrite :
        deltaPlus η' q' ε₀ n u + (1 + ε) * deltaMinus η' q' w' ε₀ n u =
        (eps0Param ε + ((1 - q') / (2 * q')) * η' * (1 + eps0Param ε) +
          (q' / (2 * (1 - q') * η')) * eps0Param ε + (1 / ((n - u - 1 : ℕ) : ℝ)) / (2 * η')) +
        (1 + ε) * (η' * (1 + eps0Param ε) + w' * (1 + eps0Param ε) / 2 - eps0Param ε +
          η' ^ 2 * (1 + eps0Param ε) / (2 * q' * w') +
          eps0Param ε / (2 * (1 - q') * w') + (1 / ((n - u - 1 : ℕ) : ℝ)) / (2 * w')) := by
      simp only [deltaPlus, deltaMinus, ε₀]
      ring
    linarith only [hcore, hrewrite]
  -- Apply Lemma 2 Part (a)
  obtain ⟨S, hSW, hSgt, _, hNR, _, hdeg_gt, hdeg_pos⟩ :=
    lemma2a_regularize_exact G W hW2 hE (by linarith only [hq_ge]) hε₀_pos.le hε0 hcap
      hu1 hu2 hx1 hx2 hux hw1 hrem hδ
  have hSgt_qn : q * (n : ℝ) < (S.card : ℝ) := by
    have hlt : ((n - u - w₀ : ℕ) : ℝ) < (S.card : ℝ) := by exact_mod_cast hSgt
    linarith only [hrem, hlt]
  have h1ε_lt_q : 1 - ε < q := by
    rw [hq_eq, hθ_eq]
    have h1 : 2 * s * ε / 3 < ε := by
      have hs_lt : 2 * s / 3 < 1 := by
        have hs_le1 : s ≤ 1 := by simp only [s]; rw [div_le_one h1ε_pos]; linarith only [hε0]
        linarith only [hs_le1]
      nlinarith only [hs_lt, hε0]
    linarith only [h1]
  have hSgt_1ε : (1 - ε) * (n : ℝ) < (S.card : ℝ) := by
    have h1 : (1 - ε) * (n : ℝ) < q * (n : ℝ) := mul_lt_mul_of_pos_right h1ε_lt_q hn_pos
    linarith only [h1, hSgt_qn]
  exact ⟨S, hSW, hSgt_qn, hSgt_1ε, hNR, hdeg_gt, hdeg_pos⟩

end Regularize

end ImprovedAKS
