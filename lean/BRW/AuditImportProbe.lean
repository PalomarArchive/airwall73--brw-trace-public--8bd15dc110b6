module

public import BRW.EternalInverse
public import BRW.EternalReroot
public import BRW.ProofCuttingIdentity
public import BRW.ProofCuttingIdentityFinal
public import BRW.CrossingPotentialConditional
public import BRW.ProofCutIntensity
public import BRW.CutVisitExchange
public import BRW.CutPotentialMoment
public import BRW.ProofOutsideEstimate
public import BRW.AuditRound08
public import BRW.AuditRound09
public import BRW.AuditRound10

@[expose] public section

/-! Regression test for the joint imports of the visit cut and inverse moment proofs. -/

open BRW BRW.Cut

example (p : CriticalOffspring) : VisitCutIdentity p ∧ ReciprocalVisitsBound p :=
  ⟨cuttingIdentity_visits p, reciprocal_visits_bound p⟩
