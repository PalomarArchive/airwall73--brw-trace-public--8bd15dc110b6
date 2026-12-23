module

public import BRW.MergedFlow
public import BRW.MergedRecurrence

@[expose] public section

/-! Dec23 Theorems 1.1 and 1.2 on the original critical finite-variance
offspring class. The first return is at a strictly positive time. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BRW
open Merged
namespace Construction

theorem main_merged :
    (∀ p : CriticalOffspring, ∀ᵐ ω ∂spatialLaw p 5, firstReturn ω < 1) ∧
    (∀ (p : CriticalOffspring) (d : ℕ) (h : 6 ≤ d),
      letI : NeZero d := ⟨by omega⟩
      ∀ᵐ ω ∂spatialLaw p d, firstReturn ω = 1) := by
  refine ⟨transience,?_⟩
  intro p d h
  let : NeZero d := ⟨by omega⟩
  exact recurrence p h

theorem flow_merged (p : CriticalOffspring) :
    (∃ θ : Simplified.ShiftSample → LatticeCurrent, IsRandomUnit p θ ∧
      (∫⁻ t, (traceNet t.1.1).energy (restrictFlow t.1.1 (θ t)) ∂Simplified.shiftExperiment p) < ⊤) ∧
    (∫⁻ ω, traceInfResistance ω ∂spatialLaw p 5) < ⊤ := by
  obtain ⟨θ,hu,h,h'⟩ := (random_flow p).2
  exact ⟨⟨θ,hu,h'⟩,h.trans_lt h'⟩

end Construction
end BRW
