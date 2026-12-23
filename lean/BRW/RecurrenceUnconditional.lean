module

public import BRW.RecurrenceFromCutPairBalance
public import BRW.ProofContactsGrowLinearly
public import BRW.ProofGluingIdentifications
public import BRW.ProofGluingReconstruction
public import BRW.ProofGluingFibreIdentification

@[expose] public section

/-! # The recurrence half of Theorem 1.6, unconditionally

For `d ≥ 6` the simple random walk on the spatial trace of the critical branching random
walk is recurrent. Every hypothesis of `recurrence_conditional` is now discharged:

* `PublicUniformExchange` comes from `FixedBoundaryBalance`
  (`publicUniformExchange_iff_fixedBoundaryBalance`);
* `FixedBoundaryBalance` comes from the gluing identification
  (`fixedBoundaryBalance_of_gluingFibreIdentification`), which for `d ≥ 6` needs only the
  diagram reconstruction (`gluingFibreIdentification_of_six_le`), which in turn is built
  from plane recovery and exterior replay;
* `ContactsGrowLinearly` is `contactsGrowLinearly_proved`.
-/

noncomputable section
open MeasureTheory LatticeProb
namespace BRW

open Recurrence in
/-- Theorem 1.6, `d ≥ 6` branch: on the spatial trace of a critical branching random walk
in dimension at least six, the simple random walk is almost surely recurrent. -/
theorem recurrence_unconditional (p : CriticalOffspring) (d : ℕ) [NeZero d]
    (hd : 6 ≤ d) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 := by
  have hPair : Recurrence.FixedBoundaryBalance (Recurrence.section5Weights p d) :=
    Recurrence.NamedCut.fixedBoundaryBalance_of_gluingFibreIdentification
      (Recurrence.section5Weights p d) hd
      (Recurrence.NamedCut.gluingFibreIdentification_of_six_le
        (Recurrence.section5Weights p d) hd
        (Recurrence.NamedCut.gluingDiagramReconstruction_proved
          (Recurrence.section5Weights p d)
          (Recurrence.NamedCut.gluingPlaneRecovery_proved _)
          (Recurrence.NamedCut.gluingExteriorReplay_proved _)))
  exact recurrence_of_fixedBoundaryBalance p d hd hPair
    (contactsGrowLinearly_proved p d hd)

end BRW
