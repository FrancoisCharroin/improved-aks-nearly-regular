import ImprovedAKS

/-!
# Axiom Audit for ImprovedAKS

Confirms every bridge lemma, auxiliary lemma, and main theorem depends ONLY on the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with ZERO `sorryAx`
and ZERO custom axioms.
-/

#print axioms ImprovedAKS.degIn_eq_induce_degree
#print axioms ImprovedAKS.edgeCount_eq_induce_card_edgeFinset
#print axioms ImprovedAKS.turan_indep_set
#print axioms ImprovedAKS.turan_indep_set_pairDensity
#print axioms ImprovedAKS.lemma1_density_increment
#print axioms ImprovedAKS.lemma2a_regularize_exact
#print axioms ImprovedAKS.lemma2b_regularize_sharp
#print axioms ImprovedAKS.C_sharp_le_C_rat
#print axioms ImprovedAKS.tendsto_C_rat_27_4
#print axioms ImprovedAKS.theorem1a_dense_sharp
#print axioms ImprovedAKS.theorem1b_dense_linear_half
#print axioms ImprovedAKS.theorem1b_dense_universal_half
#print axioms ImprovedAKS.theorem1b_dense_universal_one
#print axioms ImprovedAKS.theorem2a_general_universal
#print axioms ImprovedAKS.theorem2b_general_sharp
#print axioms ImprovedAKS.corollary2_1_dichotomy
