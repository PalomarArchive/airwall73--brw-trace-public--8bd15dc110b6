module

public import BRW.RecurrenceSingleBoundaryEdge
public import BRW.RecurrenceConditional

@[expose] public section

/-! High-dimensional conditional recurrence using the remaining single-pair
probability identity of Proposition 5.6. -/

open MeasureTheory
namespace BRW
open Recurrence

theorem recurrence_of_fixedBoundaryBalance (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (hPair : FixedBoundaryBalance (section5Weights p d))
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 :=
  recurrence_conditional p d hd
    ((publicUniformExchange_iff_fixedBoundaryBalance _ hd).mpr hPair) hContacts

end BRW

#print axioms BRW.recurrence_of_fixedBoundaryBalance
