import ImprovedAKS.Defs
import ImprovedAKS.Turan
import ImprovedAKS.DensityIncrement
import ImprovedAKS.Regularize
import ImprovedAKS.MainTheorems
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Improved Alon–Krivelevich–Sudakov (AKS) Regular Subgraph Bounds

End-to-end deterministic Lean 4 + Mathlib formalization of the modified AKS proof
removing the `ln(1/ε)` factor from both Dense AKS (Theorem 1) and General AKS (Theorem 2),
achieving the sharp constant `C* = 27/4` (`4/27` in General AKS and `8/81` in Corollary 2.1).

This root module also certifies that `degIn G S v` and `edgeCount G S` coincide identically
with Mathlib's `SimpleGraph.degree` and `SimpleGraph.edgeFinset.card` on `G.induce (S : Set V)`.
-/

open scoped BigOperators
open Classical

namespace ImprovedAKS

/-- Bridge to Mathlib: `degIn G S v` equals the Mathlib `SimpleGraph.degree` of `v`
in the induced subgraph `G.induce (S : Set V)`. -/
lemma degIn_eq_induce_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : S) :
    degIn G S v.1 = (G.induce (S : Set V)).degree v := by
  unfold degIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hw.2
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, Subtype.eta w w.2⟩

/-- Bridge to Mathlib: `edgeCount G S` equals the Mathlib `edgeFinset.card` of the
induced subgraph `G.induce (S : Set V)`. -/
lemma edgeCount_eq_induce_card_edgeFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    edgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  have hsum : twoEdges G S = ∑ v : S, (G.induce (S : Set V)).degree v := by
    unfold twoEdges
    rw [← Finset.sum_coe_sort S (degIn G S)]
    exact Finset.sum_congr rfl fun v _ => degIn_eq_induce_degree G S v
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))
  have h2 : 2 * edgeCount G S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [two_mul_edgeCount, hsum]
    convert hhand
  omega

end ImprovedAKS
