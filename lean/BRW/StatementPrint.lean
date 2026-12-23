module

public import BRW.MainRefFree
public import BRW.OrdinaryPoint
public import BRW.OrdinaryStopping
public import BRW.EternalReroot
public import BRW.EternalInverse
public import BRW.CutVisitExchange

@[expose] public section

open BRW BRW.Cut MeasureTheory LatticeProb

#check @BRW.Ord.survival_radius
#check @BRW.Ord.point_hit
#check @BRW.Cut.reroot_visits
#check @BRW.Cut.reciprocal_visits_bound
#check @BRW.Cut.cuttingIdentity_visits
#check @BRW.Cut.cuttingIdentity_proved
#check @BRW.transience_reffree
#check @BRW.main_reffree
#check @BRW.ordinaryRadiusTail_reffree
#check @BRW.Five.telescope_at_rate
#check @BRW.Five.shell_allRates
#check @BRW.Five.fullCubeGradient_allRates
#check @BRW.Cut.exchange_onObservation_visits
#check @BRW.exists_cutIntensity_reffree

#print axioms BRW.Cut.reroot_visits
#print axioms BRW.Cut.reciprocal_visits_bound
#print axioms BRW.Cut.cuttingIdentity_visits
#print axioms BRW.transience_reffree
#print axioms BRW.main_reffree
