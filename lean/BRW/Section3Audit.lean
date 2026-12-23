module

public import BRW.CompletionReweight
public import BRW.ObservationInvariance
public import BRW.SpineCandidates
public import BRW.StarNetworkProperties
public import BRW.UnorderedPairs

@[expose] public section

/-! Kernel dependency audit for §3. Printing the dependencies of a Prop
definition checks its construction only. -/

#print axioms BRW.childTerminal_exists_iff
#print axioms BRW.TruePair.unique_partner
#print axioms BRW.TruePair.opposite
#print axioms BRW.encard_bondTerminals
#print axioms BRW.finite_bondTerminals_ae
#print axioms BRW.truePair_mem_bondTruePairs
#print axioms BRW.names_independent
#print axioms BRW.name_uniform
#print axioms BRW.names_injective_ae
#print axioms BRW.Shearer.F_nonneg
#print axioms BRW.Shearer.sum_containing
#print axioms BRW.Shearer.bondLaw_contains
#print axioms BRW.Shearer.conditionedLaw_adjoin
#print axioms BRW.treeBondLaw_contains
#print axioms BRW.bondLaw_contains_unordered
#print axioms BRW.treeCompletion_indep
#print axioms BRW.treeRandomization_good
#print axioms BRW.observeTree_invariant
#print axioms BRW.observeDraw_conductance
#print axioms BRW.observeDraw_edgesOn
#print axioms BRW.observeDraw_mass_le
#print axioms BRW.treeRandomization_mass_le
#print axioms BRW.candidate_endpoints_mem
#print axioms BRW.candidate_conductance_pos
#print axioms BRW.candidate_loopless
#print axioms BRW.finite_incident_candidates
#print axioms BRW.Cut.leaf_probability_pos
#print axioms BRW.Cut.Forest.randomization_good
#print axioms BRW.Cut.kesten_spine_crossings_ae
#print axioms BRW.Cut.PalmNormalized
#print axioms BRW.Cut.CuttingIdentityStatement
