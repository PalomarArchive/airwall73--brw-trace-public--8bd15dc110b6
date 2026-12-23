module

public import BRW.TransienceConditional
public import BRW.FiveUpstreamStatements
public import BRW.CutPotentialMoment
public import BRW.SpineEdgeOrientation
public import BRW.KilledHittingLaw

@[expose] public section

/-! Kernel dependency checks for the conditional chain and its auxiliary bridges. -/

#check BRW.transience_conditional
#print axioms BRW.Cut.exchange_onObservation
#print axioms BRW.Cut.conditional_exchange
#print axioms BRW.Cut.cutGradient_ae
#print axioms BRW.Cut.crossingPotential_finite_of_forestMoment
#print axioms BRW.Cut.measurable_observeDraw
#print axioms BRW.Cut.transfer_cut_observation_ae
#print axioms BRW.Cut.observation_marginal_of_rootNormalized
#print axioms BRW.Cut.namedSpineEdge_injective
#print axioms BRW.Cut.spineCrossingCount_eq_indicator
#print axioms BRW.Cut.traversal_directions_disjoint
#print axioms BRW.Cut.signedSpineTraversal_eq_counts
#print axioms BRW.Five.observationLaw_probability
#print axioms BRW.Five.ae_draw_of_ae_observation
#print axioms BRW.Five.treeRandomization_geometry
#print axioms BRW.Five.observeDraw_finiteCore
#print axioms BRW.Five.weightedCurrent_ae_of_outside
#print axioms BRW.Five.shellEnergy_of_eventual
#print axioms BRW.Five.observeDraw_finiteBondEnergy
#print axioms BRW.Five.energy_lower_bound
#print axioms BRW.killedVoltage_minimizes
#print axioms BRW.killedVoltage_harmonic
#print axioms BRW.trace_hitBeforeKillingBy_tendsto
#print axioms BRW.traceKilledVoltage_eq_hitting_probability
#print axioms BRW.rootEnergyLowerBound_of_killedVoltageEnergy
#print axioms BRW.summable_heat_of_rootEnergyLowerBound
#print axioms BRW.walkLaw_map_singleton_heat
#print axioms BRW.returnsInfinitelyOften_null_of_summable
#print axioms BRW.Five.traceReturnProb_zero_of_energy
#print axioms BRW.Five.transience_of_weighted
#print axioms BRW.Five.weighted_current_of_cut_outside
#print axioms BRW.transience_conditional
#print axioms BRW.transience_conditional_of_rootNormalized
