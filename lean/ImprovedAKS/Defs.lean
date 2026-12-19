import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Foundational Graph Definitions for Improved AKS

Core definitions on finite simple graphs `G : SimpleGraph V` (`[Fintype V] [DecidableEq V]`):
- `degIn G S v`: degree of vertex `v` in the induced subgraph `G[S]`.
- `twoEdges G S`: `∑ v ∈ S, degIn G S v = 2 * e(G[S])`.
- `edgeCount G S`: `e(G[S]) = twoEdges G S / 2`.
- `crossEdges G A B`: number of edges between `A` and `B`.
- `pairDensity G S`: `e(G[S]) / binom(|S|, 2) = twoEdges G S / (|S| * (|S| - 1))`.
- `quadDensity G S`: `2 * e(G[S]) / |S|^2 = twoEdges G S / |S|^2`.
- `IsNearlyRegular G S c`: `∀ u ∈ S, ∀ v ∈ S, deg_{G[S]}(u) ≤ c * deg_{G[S]}(v)`.
- `IsIndepSet G S`: `∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v`.
- Exact double-counting identities (union decomposition, subset-averaging over `powersetCard`,
  top-`k` vertex selection).
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

section BasicDefs

variable {V : Type*}

/-- Degree of vertex `v` in the induced subgraph `G[S]`, i.e., number of neighbors of `v` in `S`. -/
noncomputable def degIn (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Twice the number of edges in the induced subgraph `G[S]`. -/
noncomputable def twoEdges (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

/-- Number of edges in the induced subgraph `G[S]`. -/
noncomputable def edgeCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  twoEdges G S / 2

/-- Number of edges between `A` and `B` (for disjoint `A, B`). -/
noncomputable def crossEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (B.filter (G.Adj u)).card

/-- Standard AKS edge density `e(G[S]) / C(|S|, 2) = 2 e(G[S]) / (|S| (|S| - 1))`. -/
noncomputable def pairDensity (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (twoEdges G S : ℝ) / ((S.card : ℝ) * ((S.card : ℝ) - 1))

/-- Quadratic edge density `2 e(G[S]) / |S|^2`. -/
noncomputable def quadDensity (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (twoEdges G S : ℝ) / ((S.card : ℝ) ^ 2)

/-- A subset `S` induces a `c`-nearly regular subgraph of `G` if `Δ(G[S]) ≤ c * δ(G[S])`,
i.e., `deg_{G[S]}(u) ≤ c * deg_{G[S]}(v)` for all `u, v ∈ S`.
Empty, singleton, and independent sets satisfy this trivially (`0 ≤ c * 0`). -/
def IsNearlyRegular (G : SimpleGraph V) (S : Finset V) (c : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (degIn G S u : ℝ) ≤ c * (degIn G S v : ℝ)

/-- A subset `S` is an independent set in `G`. -/
def IsIndepSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-! ### Basic degree and edge lemmas -/

lemma degIn_empty (G : SimpleGraph V) (v : V) : degIn G ∅ v = 0 := by
  simp [degIn]

lemma degIn_singleton_self (G : SimpleGraph V) (v : V) : degIn G {v} v = 0 := by
  simp [degIn]

lemma degIn_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) (v : V) :
    degIn G S v ≤ degIn G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma degIn_le_card_sub_one [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∈ S) : degIn G S v ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_erase]
    exact ⟨fun h => G.loopless.irrefl v (h ▸ hw.2), hw.1⟩
  calc degIn G S v
      ≤ (S.erase v).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hv

lemma degIn_union_disjoint [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : Disjoint A B) (v : V) :
    degIn G (A ∪ B) v = degIn G A v + degIn G B v := by
  unfold degIn
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h)

lemma degIn_insert_of_notMem [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hv : v ∉ S) :
    degIn G (insert v S) w = (if G.Adj w v then 1 else 0) + degIn G S w := by
  have hdisj : Disjoint {v} S := Finset.disjoint_singleton_left.mpr hv
  rw [← Finset.singleton_union, degIn_union_disjoint hdisj]
  unfold degIn
  rw [Finset.filter_singleton]
  split_ifs <;> simp

lemma crossEdges_symm (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp [G.adj_comm]

lemma sum_degIn_union_left [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : Disjoint A B) :
    ∑ u ∈ A, degIn G (A ∪ B) u = twoEdges G A + crossEdges G A B := by
  calc ∑ u ∈ A, degIn G (A ∪ B) u
      = ∑ u ∈ A, (degIn G A u + degIn G B u) :=
        Finset.sum_congr rfl fun u _ => degIn_union_disjoint h u
    _ = ∑ u ∈ A, degIn G A u + ∑ u ∈ A, degIn G B u := Finset.sum_add_distrib
    _ = twoEdges G A + crossEdges G A B := rfl

lemma twoEdges_empty (G : SimpleGraph V) : twoEdges G ∅ = 0 := by
  simp [twoEdges]

lemma twoEdges_singleton (G : SimpleGraph V) (v : V) : twoEdges G {v} = 0 := by
  simp [twoEdges, degIn_singleton_self]

lemma twoEdges_union_disjoint [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : Disjoint A B) :
    twoEdges G (A ∪ B) = twoEdges G A + twoEdges G B + 2 * crossEdges G A B := by
  have hA : ∑ u ∈ A, degIn G (A ∪ B) u = twoEdges G A + crossEdges G A B :=
    sum_degIn_union_left h
  have hB : ∑ v ∈ B, degIn G (A ∪ B) v = twoEdges G B + crossEdges G B A := by
    rw [Finset.union_comm]
    exact sum_degIn_union_left h.symm
  calc twoEdges G (A ∪ B)
      = ∑ v ∈ A ∪ B, degIn G (A ∪ B) v := rfl
    _ = (∑ u ∈ A, degIn G (A ∪ B) u) + (∑ v ∈ B, degIn G (A ∪ B) v) := Finset.sum_union h
    _ = (twoEdges G A + crossEdges G A B) + (twoEdges G B + crossEdges G B A) := by rw [hA, hB]
    _ = twoEdges G A + twoEdges G B + 2 * crossEdges G A B := by
        rw [crossEdges_symm G B A]; omega

lemma twoEdges_insert [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∉ S) :
    twoEdges G (insert v S) = twoEdges G S + 2 * degIn G S v := by
  have hdisj : Disjoint {v} S := Finset.disjoint_singleton_left.mpr hv
  rw [← Finset.singleton_union, twoEdges_union_disjoint hdisj, twoEdges_singleton]
  simp [crossEdges, degIn]

lemma twoEdges_even [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Even (twoEdges G S) := by
  induction S using Finset.induction with
  | empty => simp [twoEdges_empty]
  | insert a s ha ih =>
    rw [twoEdges_insert ha]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + degIn G s a, by omega⟩

lemma two_mul_edgeCount [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    2 * edgeCount G S = twoEdges G S := by
  rcases twoEdges_even G S with ⟨k, hk⟩
  unfold edgeCount
  omega

lemma twoEdges_le_mul_sub_one [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    twoEdges G S ≤ S.card * (S.card - 1) := by
  calc twoEdges G S
      = ∑ v ∈ S, degIn G S v := rfl
    _ ≤ ∑ _v ∈ S, (S.card - 1) :=
        Finset.sum_le_sum fun v hv => degIn_le_card_sub_one hv
    _ = S.card * (S.card - 1) := by simp

lemma twoEdges_mono [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) :
    twoEdges G A ≤ twoEdges G B := by
  have hU : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset h).symm
  rw [hU, twoEdges_union_disjoint Finset.disjoint_sdiff]
  omega

lemma twoEdges_sdiff_eq [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) :
    twoEdges G B - twoEdges G (B \ A) = twoEdges G A + 2 * crossEdges G A (B \ A) := by
  have hU : twoEdges G B = twoEdges G A + twoEdges G (B \ A) + 2 * crossEdges G A (B \ A) := by
    have := twoEdges_union_disjoint (G := G) (A := A) (B := B \ A) Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset h] at this
  omega

lemma sum_degIn_subset_eq [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) :
    ∑ u ∈ A, degIn G B u = twoEdges G A + crossEdges G A (B \ A) := by
  have := sum_degIn_union_left (G := G) (A := A) (B := B \ A) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset h] at this

/-! ### Density bounds -/

lemma pairDensity_nonneg (G : SimpleGraph V) (S : Finset V) :
    0 ≤ pairDensity G S := by
  unfold pairDensity
  by_cases h : S.card ≤ 1
  · have h0 : (S.card : ℝ) * ((S.card : ℝ) - 1) = 0 := by
      interval_cases S.card <;> simp
    simp [h0]
  · push Not at h
    have hpos : (0 : ℝ) < (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h
      nlinarith
    exact div_nonneg (Nat.cast_nonneg _) hpos.le

lemma pairDensity_le_one [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    pairDensity G S ≤ 1 := by
  unfold pairDensity
  by_cases h : S.card ≤ 1
  · have h0 : (S.card : ℝ) * ((S.card : ℝ) - 1) = 0 := by
      interval_cases S.card <;> simp
    simp [h0]
  · push Not at h
    have h1 : 1 ≤ S.card := by omega
    have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
    have hpos : (0 : ℝ) < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
    rw [div_le_one hpos]
    have hle : (twoEdges G S : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast twoEdges_le_mul_sub_one G S
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) h1)
    rw [Nat.cast_mul, hsub] at hle
    exact hle

lemma twoEdges_eq_pairDensity_mul {G : SimpleGraph V} {S : Finset V} (h : 2 ≤ S.card) :
    (twoEdges G S : ℝ) = pairDensity G S * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  unfold pairDensity
  have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
  have hne : (S.card : ℝ) * ((S.card : ℝ) - 1) ≠ 0 := by nlinarith
  exact (div_mul_cancel₀ _ hne).symm

lemma card_ge_two_of_pairDensity_pos {G : SimpleGraph V} {S : Finset V}
    (hp : 0 < pairDensity G S) : 2 ≤ S.card := by
  by_contra h
  push Not at h
  have h1 : S.card ≤ 1 := by omega
  have h0 : (S.card : ℝ) * ((S.card : ℝ) - 1) = 0 := by
    interval_cases S.card <;> simp
  unfold pairDensity at hp
  simp [h0] at hp

lemma quadDensity_nonneg (G : SimpleGraph V) (S : Finset V) :
    0 ≤ quadDensity G S := by
  unfold quadDensity
  exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma quadDensity_le_one [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    quadDensity G S ≤ 1 := by
  unfold quadDensity
  by_cases h : S.card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    have hle : (twoEdges G S : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast twoEdges_le_mul_sub_one G S
    have h1 : (S.card * (S.card - 1) : ℕ) ≤ S.card * S.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hle2 : (twoEdges G S : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) :=
      hle.trans (by exact_mod_cast h1)
    simpa [sq] using hle2

lemma twoEdges_eq_quadDensity_mul {G : SimpleGraph V} {S : Finset V} (h : 0 < S.card) :
    (twoEdges G S : ℝ) = quadDensity G S * ((S.card : ℝ) ^ 2) := by
  unfold quadDensity
  have hne : (S.card : ℝ) ^ 2 ≠ 0 := by positivity
  exact (div_mul_cancel₀ _ hne).symm

lemma card_ge_two_of_quadDensity_pos [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hp : 0 < quadDensity G S) : 2 ≤ S.card := by
  by_contra h
  push Not at h
  have hle := twoEdges_le_mul_sub_one G S
  have h0 : S.card * (S.card - 1) = 0 := by
    have : S.card ≤ 1 := by omega
    interval_cases S.card <;> rfl
  have htwo : twoEdges G S = 0 := by omega
  unfold quadDensity at hp
  simp [htwo] at hp

/-! ### Independence and Near-Regularity lemmas -/

lemma IsIndepSet.degIn_eq_zero {G : SimpleGraph V} {S : Finset V}
    (hI : IsIndepSet G S) {v : V} (hv : v ∈ S) : degIn G S v = 0 := by
  unfold degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw
  exact hI v hv w hw

lemma IsIndepSet.isNearlyRegular {G : SimpleGraph V} {S : Finset V}
    (hI : IsIndepSet G S) (c : ℝ) : IsNearlyRegular G S c := by
  intro u hu v hv
  simp [hI.degIn_eq_zero hu, hI.degIn_eq_zero hv]

lemma isNearlyRegular_of_card_le_one [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.card ≤ 1) (c : ℝ) : IsNearlyRegular G S c := by
  intro u hu v hv
  have hu0 : degIn G S u = 0 := by
    have := degIn_le_card_sub_one (G := G) hu; omega
  have hv0 : degIn G S v = 0 := by
    have := degIn_le_card_sub_one (G := G) hv; omega
  simp [hu0, hv0]

lemma isNearlyRegular_of_bounds {G : SimpleGraph V} {S : Finset V} {c lo hi : ℝ}
    (hlo : 0 < lo) (hratio : hi ≤ c * lo)
    (hmin : ∀ v ∈ S, lo ≤ (degIn G S v : ℝ))
    (hmax : ∀ u ∈ S, (degIn G S u : ℝ) ≤ hi) :
    IsNearlyRegular G S c := by
  intro u hu v hv
  have hhi : 0 ≤ hi := (Nat.cast_nonneg (degIn G S u)).trans (hmax u hu)
  have hc : 0 ≤ c := by nlinarith
  calc (degIn G S u : ℝ)
      ≤ hi := hmax u hu
    _ ≤ c * lo := hratio
    _ ≤ c * (degIn G S v : ℝ) := mul_le_mul_of_nonneg_left (hmin v hv) hc

/-! ### Top-k vertex selection (by arbitrary score function) -/

/-- For any finite set `W`, score `f : V → ℕ`, and `k ≤ W.card`, there exists a subset `U ⊆ W`
of exact cardinality `k` whose elements have scores at least as large as every element in `W \ U`. -/
lemma exists_top_subset [DecidableEq V] (W : Finset V) (f : V → ℕ) :
    ∀ k ≤ W.card, ∃ U ⊆ W, U.card = k ∧ ∀ u ∈ U, ∀ w ∈ W \ U, f w ≤ f u := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, hUW, hUcard, hUmax⟩ := ih (Nat.le_of_succ_le hk)
    have hrem : (W \ U).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hUW]
      omega
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (W \ U) f hrem
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv_mem).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv_mem).2
    refine ⟨insert v U, Finset.insert_subset hvW hUW, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvU, hUcard]
    · intro u hu w hw
      have hw_sdiff : w ∈ W \ U := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hw).1, fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact hv_max w hw_sdiff
      · exact hUmax u huU w hw_sdiff

/-! ### Exact double-counting over `powersetCard` -/

/-- Exact sum of `crossEdges G U X` over all `X ∈ R.powersetCard x` (for `1 ≤ x`). -/
lemma sum_powersetCard_crossEdges [DecidableEq V] (G : SimpleGraph V) (U R : Finset V)
    {x : ℕ} (hx : 1 ≤ x) :
    ∑ X ∈ R.powersetCard x, crossEdges G U X =
      (R.card - 1).choose (x - 1) * crossEdges G U R := by
  unfold crossEdges
  simp_rw [Finset.card_filter]
  have h1 : ∀ u ∈ U, ∑ X ∈ R.powersetCard x, ∑ v ∈ X, (if G.Adj u v then 1 else 0) =
      ∑ v ∈ R, (if G.Adj u v then (R.card - 1).choose (x - 1) else 0) := by
    intro u _
    have hrewrite : ∀ X ∈ R.powersetCard x,
        ∑ v ∈ X, (if G.Adj u v then (1 : ℕ) else 0) =
        ∑ v ∈ R, (if v ∈ X ∧ G.Adj u v then 1 else 0) := by
      intro X hX
      have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
      rw [← Finset.sum_subset hXR]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [hv]
      · intro v _ hvX
        simp [hvX]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, and_true, ↓reduceIte]
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : ((R.powersetCard x).filter (fun X => v ∈ X)).card =
          ((R.erase v).powersetCard (x - 1)).card := by
        refine Finset.card_bij (fun X _ => X.erase v) ?_ ?_ ?_
        · intro X hX
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase v hX.1.1, by rw [Finset.card_erase_of_mem hX.2, hX.1.2]⟩
        · intro X₁ hX₁ X₂ hX₂ hEq
          rw [Finset.mem_filter] at hX₁ hX₂
          have := congrArg (insert v) hEq
          rwa [Finset.insert_erase hX₁.2, Finset.insert_erase hX₂.2] at this
        · intro Y hY
          rw [Finset.mem_powersetCard] at hY
          have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (hY.1 h)).1 rfl
          refine ⟨insert v Y, ?_, Finset.erase_insert hvY⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset hv (hY.1.trans (Finset.erase_subset v R)), ?_⟩,
            Finset.mem_insert_self v Y⟩
          rw [Finset.card_insert_of_notMem hvY, hY.2]
          omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]
    · simp [hadj]
  calc ∑ X ∈ R.powersetCard x, ∑ u ∈ U, ∑ v ∈ X, (if G.Adj u v then 1 else 0)
      = ∑ u ∈ U, ∑ X ∈ R.powersetCard x, ∑ v ∈ X, (if G.Adj u v then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ u ∈ U, ∑ v ∈ R, (if G.Adj u v then (R.card - 1).choose (x - 1) else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ u ∈ U, (R.card - 1).choose (x - 1) * ∑ v ∈ R, (if G.Adj u v then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    _ = (R.card - 1).choose (x - 1) * ∑ u ∈ U, ∑ v ∈ R, (if G.Adj u v then 1 else 0) := by
        rw [Finset.mul_sum]

/-- Exact sum of `twoEdges G X` over all `X ∈ R.powersetCard x` (for `2 ≤ x`). -/
lemma sum_powersetCard_twoEdges [DecidableEq V] (G : SimpleGraph V) (R : Finset V)
    {x : ℕ} (hx : 2 ≤ x) :
    ∑ X ∈ R.powersetCard x, twoEdges G X =
      (R.card - 2).choose (x - 2) * twoEdges G R := by
  unfold twoEdges degIn
  simp_rw [Finset.card_filter]
  have hrewrite : ∀ X ∈ R.powersetCard x,
      ∑ u ∈ X, ∑ v ∈ X, (if G.Adj u v then (1 : ℕ) else 0) =
      ∑ u ∈ R, ∑ v ∈ R, (if u ∈ X ∧ v ∈ X ∧ G.Adj u v then 1 else 0) := by
    intro X hX
    have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
    rw [← Finset.sum_subset hXR]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset hXR]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [hu, hv]
      · intro v _ hvX
        simp [hvX]
    · intro u _ huX
      simp [huX]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  have hinner : ∀ u ∈ R,
      ∑ X ∈ R.powersetCard x, ∑ v ∈ R, (if u ∈ X ∧ v ∈ X ∧ G.Adj u v then (1 : ℕ) else 0) =
      (R.card - 2).choose (x - 2) * ∑ v ∈ R, (if G.Adj u v then 1 else 0) := by
    intro u hu
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases hadj : G.Adj u v
    · have huv : u ≠ v := G.ne_of_adj hadj
      simp only [hadj, and_true, ↓reduceIte, mul_one]
      rw [Finset.sum_boole, Nat.cast_id]
      have hv_er : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hbij : ((R.powersetCard x).filter (fun X => u ∈ X ∧ v ∈ X)).card =
          (((R.erase u).erase v).powersetCard (x - 2)).card := by
        refine Finset.card_bij (fun X _ => (X.erase u).erase v) ?_ ?_ ?_
        · intro X hX
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
          rw [Finset.mem_powersetCard]
          have hvXu : v ∈ X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hX.2.2⟩
          refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hX.1.1), ?_⟩
          rw [Finset.card_erase_of_mem hvXu, Finset.card_erase_of_mem hX.2.1, hX.1.2]
          omega
        · intro X₁ hX₁ X₂ hX₂ hEq
          rw [Finset.mem_filter] at hX₁ hX₂
          have hv1 : v ∈ X₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hX₁.2.2⟩
          have hv2 : v ∈ X₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hX₂.2.2⟩
          have h1 := congrArg (insert v) hEq
          rw [Finset.insert_erase hv1, Finset.insert_erase hv2] at h1
          have h2 := congrArg (insert u) h1
          rwa [Finset.insert_erase hX₁.2.1, Finset.insert_erase hX₂.2.1] at h2
        · intro Y hY
          rw [Finset.mem_powersetCard] at hY
          have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (hY.1 h)).1 rfl
          have huY : u ∉ Y := fun h =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hY.1 h))).1 rfl
          have hu_ins : u ∉ insert v Y := by
            simp [huv, huY]
          refine ⟨insert u (insert v Y), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            have hsub : insert u (insert v Y) ⊆ R :=
              Finset.insert_subset hu (Finset.insert_subset hv
                (hY.1.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u R))))
            refine ⟨⟨hsub, ?_⟩, Finset.mem_insert_self u _,
              Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
            rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvY, hY.2]
            omega
          · rw [Finset.erase_insert hu_ins, Finset.erase_insert hvY]
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv_er,
        Finset.card_erase_of_mem hu]
      have : R.card - 1 - 1 = R.card - 2 := by omega
      rw [this]
    · simp [hadj]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Exact binomial ratio identity: `M * C(M - 1, x - 1) = x * C(M, x)` for `1 ≤ x ≤ M`. -/
lemma nat_mul_choose_pred {M x : ℕ} (hx : 1 ≤ x) (hxM : x ≤ M) :
    M * (M - 1).choose (x - 1) = x * M.choose x := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq M' x')

/-- Exact double binomial ratio identity for `2 ≤ x ≤ M`. -/
lemma nat_mul_choose_pred2 {M x : ℕ} (hx : 2 ≤ x) (hxM : x ≤ M) :
    M * (M - 1) * (M - 2).choose (x - 2) = x * (x - 1) * M.choose x := by
  have h1 := nat_mul_choose_pred (M := M - 1) (x := x - 1) (by omega) (by omega)
  have hsubM : M - 1 - 1 = M - 2 := by omega
  have hsubx : x - 1 - 1 = x - 2 := by omega
  rw [hsubM, hsubx] at h1
  have h2 := nat_mul_choose_pred (M := M) (x := x) (by omega) hxM
  calc M * (M - 1) * (M - 2).choose (x - 2)
      = M * ((M - 1) * (M - 2).choose (x - 2)) := by ring
    _ = M * ((x - 1) * (M - 1).choose (x - 1)) := by rw [h1]
    _ = (x - 1) * (M * (M - 1).choose (x - 1)) := by ring
    _ = (x - 1) * (x * M.choose x) := by rw [h2]
    _ = x * (x - 1) * M.choose x := by ring

/-- Exact averaging identity for `twoEdges G (U ∪ X)` over all `X ∈ R.powersetCard x`
(for `Disjoint U R`, `2 ≤ R.card`, `1 ≤ x ≤ R.card`). -/
lemma avg_powersetCard_twoEdges_union [DecidableEq V] (G : SimpleGraph V) {U R : Finset V}
    (hdisj : Disjoint U R) (hR2 : 2 ≤ R.card) {x : ℕ} (hx : 1 ≤ x) (hxR : x ≤ R.card) :
    (∑ X ∈ R.powersetCard x, (twoEdges G (U ∪ X) : ℝ)) / (R.card.choose x : ℝ) =
      (twoEdges G U : ℝ) +
      2 * ((x : ℝ) / (R.card : ℝ)) * (crossEdges G U R : ℝ) +
      ((x : ℝ) * ((x : ℝ) - 1) / ((R.card : ℝ) * ((R.card : ℝ) - 1))) * (twoEdges G R : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (R.card.choose x : ℝ) := by
    exact_mod_cast Nat.choose_pos hxR
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by
    have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR2
    linarith
  have hR1_pos : (0 : ℝ) < (R.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR2
    linarith
  have hdecomp : ∀ X ∈ R.powersetCard x,
      (twoEdges G (U ∪ X) : ℝ) =
      (twoEdges G U : ℝ) + (twoEdges G X : ℝ) + 2 * (crossEdges G U X : ℝ) := by
    intro X hX
    have hUX : Disjoint U X := Disjoint.mono_right (Finset.mem_powersetCard.mp hX).1 hdisj
    have hnat := twoEdges_union_disjoint (G := G) hUX
    exact_mod_cast hnat
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← Finset.mul_sum]
  have hsumc : (∑ X ∈ R.powersetCard x, (crossEdges G U X : ℝ)) =
      ((R.card - 1).choose (x - 1) : ℝ) * (crossEdges G U R : ℝ) := by
    exact_mod_cast sum_powersetCard_crossEdges G U R hx
  have hr1 : ((R.card - 1).choose (x - 1) : ℝ) / (R.card.choose x : ℝ) =
      (x : ℝ) / (R.card : ℝ) := by
    rw [div_eq_div_iff hchoose_pos.ne' hR_pos.ne']
    have hnat := nat_mul_choose_pred (M := R.card) (x := x) hx hxR
    have hreal : (R.card : ℝ) * ((R.card - 1).choose (x - 1) : ℝ) =
        (x : ℝ) * (R.card.choose x : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum2_div : (∑ X ∈ R.powersetCard x, (twoEdges G X : ℝ)) / (R.card.choose x : ℝ) =
      ((x : ℝ) * ((x : ℝ) - 1) / ((R.card : ℝ) * ((R.card : ℝ) - 1))) * (twoEdges G R : ℝ) := by
    by_cases hx2 : 2 ≤ x
    · have hsum2 : (∑ X ∈ R.powersetCard x, (twoEdges G X : ℝ)) =
          ((R.card - 2).choose (x - 2) : ℝ) * (twoEdges G R : ℝ) := by
        exact_mod_cast sum_powersetCard_twoEdges G R hx2
      have hr2 : ((R.card - 2).choose (x - 2) : ℝ) / (R.card.choose x : ℝ) =
          (x : ℝ) * ((x : ℝ) - 1) / ((R.card : ℝ) * ((R.card : ℝ) - 1)) := by
        rw [div_eq_div_iff hchoose_pos.ne' (mul_pos hR_pos hR1_pos).ne']
        have hnat := nat_mul_choose_pred2 (M := R.card) (x := x) hx2 hxR
        have hreal : (R.card : ℝ) * ((R.card - 1 : ℕ) : ℝ) * ((R.card - 2).choose (x - 2) : ℝ) =
            (x : ℝ) * ((x - 1 : ℕ) : ℝ) * (R.card.choose x : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ R.card), Nat.cast_sub (by omega : 1 ≤ x),
          Nat.cast_one] at hreal
        linarith
      rw [hsum2, mul_div_right_comm, hr2]
    · have hx1 : x = 1 := by omega
      subst hx1
      have hzero : ∀ X ∈ R.powersetCard 1, (twoEdges G X : ℝ) = 0 := by
        intro X hX
        have hcard : X.card = 1 := (Finset.mem_powersetCard.mp hX).2
        have hle := twoEdges_le_mul_sub_one G X
        rw [hcard] at hle
        have h0 : twoEdges G X = 0 := by omega
        simp [h0]
      rw [Finset.sum_eq_zero hzero]
      simp
  rw [hsumc]
  have hsplit : ((R.card.choose x : ℝ) * (twoEdges G U : ℝ) +
      ∑ X ∈ R.powersetCard x, (twoEdges G X : ℝ) +
      2 * (((R.card - 1).choose (x - 1) : ℝ) * (crossEdges G U R : ℝ))) /
      (R.card.choose x : ℝ) =
      (twoEdges G U : ℝ) +
      2 * (((R.card - 1).choose (x - 1) : ℝ) / (R.card.choose x : ℝ)) * (crossEdges G U R : ℝ) +
      (∑ X ∈ R.powersetCard x, (twoEdges G X : ℝ)) / (R.card.choose x : ℝ) := by
    field_simp [hchoose_pos.ne']
    ring
  rw [hsplit, hr1, hsum2_div]

end BasicDefs

end ImprovedAKS
