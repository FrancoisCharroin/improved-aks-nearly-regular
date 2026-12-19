import ImprovedAKS.Defs

/-!
# Deterministic Turán Independent Set Bound

Elementary strong-induction proof of Turán's theorem:
every finite simple graph `G` on a vertex subset `S` contains an independent set `I ⊆ S` with
`|S|^2 ≤ |I| * (2 e(G[S]) + |S|)`, i.e., `|I| ≥ |S| / (d_avg(G[S]) + 1)`.
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

variable {V : Type*} [DecidableEq V]

/-- **Turán's Theorem (Exact Deterministic Form):**
Every subset `S` contains an independent set `I ⊆ S` satisfying
`|S|^2 ≤ |I| * (twoEdges G S + |S|)`. -/
theorem turan_indep_set (G : SimpleGraph V) (S : Finset V) :
    ∃ I ⊆ S, IsIndepSet G I ∧
      ((S.card : ℝ) ^ 2) ≤ (I.card : ℝ) * ((twoEdges G S : ℝ) + (S.card : ℝ)) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨v, hvS, hv_min⟩ := Finset.exists_min_image S (degIn G S) hne
      set d := degIn G S v
      set N := S.filter (G.Adj v)
      set R := insert v N
      set S' := S \ R
      have hvN : v ∉ N := by
        simp [N]
      have hRS : R ⊆ S := Finset.insert_subset hvS (Finset.filter_subset _ S)
      have hRcard : R.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hvN]
        rfl
      have hdisj : Disjoint R S' := Finset.disjoint_sdiff
      have hunion : R ∪ S' = S := Finset.union_sdiff_of_subset hRS
      have hcard_add : R.card + S'.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      -- Edge count drop: twoEdges G S - twoEdges G S' ≥ (d + 1) * d
      have hedge_union : twoEdges G S = twoEdges G R + twoEdges G S' + 2 * crossEdges G R S' := by
        rw [← hunion, twoEdges_union_disjoint hdisj]
      have hsum_R : ∑ x ∈ R, degIn G S x = twoEdges G R + crossEdges G R S' := by
        rw [← hunion, sum_degIn_union_left hdisj]
      have hsum_R_ge : R.card * d ≤ ∑ x ∈ R, degIn G S x := by
        calc R.card * d
            = ∑ _x ∈ R, d := by simp
          _ ≤ ∑ x ∈ R, degIn G S x :=
              Finset.sum_le_sum fun x hx => hv_min x (hRS hx)
      have hedge_drop : (d + 1) * d + twoEdges G S' ≤ twoEdges G S := by
        rw [← hRcard]
        omega
      by_cases hS' : S'.Nonempty
      · have hS'_lt : S'.card < n := by omega
        obtain ⟨I', hI'S', hI'indep, hI'bound⟩ := ih S'.card hS'_lt S' rfl
        have hvI' : v ∉ I' := by
          intro hv
          have hvS' := hI'S' hv
          exact (Finset.mem_sdiff.mp hvS').2 (Finset.mem_insert_self v N)
        refine ⟨insert v I', Finset.insert_subset hvS (hI'S'.trans Finset.sdiff_subset), ?_, ?_⟩
        · intro u hu w hw
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact G.loopless.irrefl _
          · intro hadj
            have hwS' := hI'S' hw'
            have hwS : w ∈ S := (Finset.mem_sdiff.mp hwS').1
            have hwN : w ∈ N := Finset.mem_filter.mpr ⟨hwS, hadj⟩
            exact (Finset.mem_sdiff.mp hwS').2 (Finset.mem_insert_of_mem hwN)
          · intro hadj
            have huS' := hI'S' hu'
            have huS : u ∈ S := (Finset.mem_sdiff.mp huS').1
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨huS, (G.adj_comm _ _).mp hadj⟩
            exact (Finset.mem_sdiff.mp huS').2 (Finset.mem_insert_of_mem huN)
          · exact hI'indep u hu' w hw'
        · rw [Finset.card_insert_of_notMem hvI', Nat.cast_add, Nat.cast_one]
          set A : ℝ := (twoEdges G S : ℝ) + (S.card : ℝ)
          set A' : ℝ := (twoEdges G S' : ℝ) + (S'.card : ℝ)
          set k : ℝ := (d : ℝ) + 1
          have hA'_pos : 0 < A' := by
            have : (1 : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hS'
            have : (0 : ℝ) ≤ (twoEdges G S' : ℝ) := Nat.cast_nonneg _
            linarith
          have hcard_eq : (S'.card : ℝ) = (S.card : ℝ) - k := by
            have : (d + 1 : ℕ) + S'.card = S.card := by omega
            have hreal : ((d : ℝ) + 1) + (S'.card : ℝ) = (S.card : ℝ) := by exact_mod_cast this
            linarith
          have hA'_le : A' ≤ A - k ^ 2 := by
            have hdrop_r : ((d : ℝ) + 1) * (d : ℝ) + (twoEdges G S' : ℝ) ≤ (twoEdges G S : ℝ) := by
              exact_mod_cast hedge_drop
            nlinarith
          have hA_sub_pos : 0 < A - k ^ 2 := lt_of_lt_of_le hA'_pos hA'_le
          have hA_pos : 0 < A := by nlinarith
          have hI'_ge : ((S.card : ℝ) - k) ^ 2 ≤ (I'.card : ℝ) * (A - k ^ 2) := by
            rw [← hcard_eq]
            exact hI'bound.trans (mul_le_mul_of_nonneg_left hA'_le (Nat.cast_nonneg _))
          have hmul : (S.card : ℝ) ^ 2 * (A - k ^ 2) ≤
              ((I'.card : ℝ) + 1) * A * (A - k ^ 2) := by
            nlinarith [sq_nonneg (A - (S.card : ℝ) * k)]
          have hfin := le_of_mul_le_mul_right hmul hA_sub_pos
          simpa [hn, A] using hfin
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        have hS'_zero : S'.card = 0 := by simp [hS']
        have hScard_eq : S.card = d + 1 := by omega
        have htwo_ge : S.card * d ≤ twoEdges G S := by
          calc S.card * d
              = ∑ _x ∈ S, d := by simp
            _ ≤ ∑ x ∈ S, degIn G S x := Finset.sum_le_sum fun x hx => hv_min x hx
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hvS, ?_, ?_⟩
        · intro u hu w hw
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
          exact G.loopless.irrefl v
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
          have htwo_r : (S.card : ℝ) * (d : ℝ) ≤ (twoEdges G S : ℝ) := by exact_mod_cast htwo_ge
          have hS_r : (S.card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hScard_eq
          rw [← hn]
          nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hn0 : n = 0 := by simpa using hn.symm
      subst hn0
      exact ⟨∅, Finset.Subset.refl _, by simp [IsIndepSet], by simp⟩

/-- Turán's theorem stated with `pairDensity` on `Finset.univ`. -/
theorem turan_indep_set_pairDensity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    ∃ I : Finset V, IsIndepSet G I ∧
      (Fintype.card V : ℝ) / (pairDensity G Finset.univ * ((Fintype.card V : ℝ) - 1) + 1) ≤
        (I.card : ℝ) := by
  obtain ⟨I, _, hIindep, hbound⟩ := turan_indep_set G Finset.univ
  refine ⟨I, hIindep, ?_⟩
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  rw [hcard] at hbound
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have htwo : (twoEdges G Finset.univ : ℝ) =
      pairDensity G Finset.univ * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    have := twoEdges_eq_pairDensity_mul (G := G) (S := (Finset.univ : Finset V)) (by simpa using hn)
    simpa [hcard] using this
  have hp : 0 ≤ pairDensity G Finset.univ := pairDensity_nonneg G Finset.univ
  have hdenom_pos : 0 < pairDensity G Finset.univ * ((Fintype.card V : ℝ) - 1) + 1 := by nlinarith
  rw [div_le_iff₀ hdenom_pos]
  have hfactor : (twoEdges G Finset.univ : ℝ) + (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) * (pairDensity G Finset.univ * ((Fintype.card V : ℝ) - 1) + 1) := by
    rw [htwo]; ring
  rw [hfactor] at hbound
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  nlinarith

/-- Turán's theorem stated with `quadDensity` on `Finset.univ` (valid for all `n ≥ 1`). -/
theorem turan_indep_set_quadDensity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) :
    ∃ I : Finset V, IsIndepSet G I ∧
      (Fintype.card V : ℝ) / (quadDensity G Finset.univ * (Fintype.card V : ℝ) + 1) ≤
        (I.card : ℝ) := by
  obtain ⟨I, _, hIindep, hbound⟩ := turan_indep_set G Finset.univ
  refine ⟨I, hIindep, ?_⟩
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  rw [hcard] at hbound
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have htwo : (twoEdges G Finset.univ : ℝ) =
      quadDensity G Finset.univ * ((Fintype.card V : ℝ) ^ 2) := by
    have := twoEdges_eq_quadDensity_mul (G := G) (S := (Finset.univ : Finset V))
      (by rw [hcard]; omega)
    simpa [hcard] using this
  have hp : 0 ≤ quadDensity G Finset.univ := quadDensity_nonneg G Finset.univ
  have hdenom_pos : 0 < quadDensity G Finset.univ * (Fintype.card V : ℝ) + 1 := by nlinarith
  rw [div_le_iff₀ hdenom_pos]
  have hfactor : (twoEdges G Finset.univ : ℝ) + (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) * (quadDensity G Finset.univ * (Fintype.card V : ℝ) + 1) := by
    rw [htwo]; ring
  rw [hfactor] at hbound
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  nlinarith

end ImprovedAKS
