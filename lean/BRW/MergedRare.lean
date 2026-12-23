module

public import BRW.MergedBinary
public import BRW.MergedLineTrace
public import BRW.MergedFlow

@[expose] public section

/-! The rare-branching example after Theorem 1.1, with the endpoint. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal
namespace BRW.Merged

theorem rare_branching :
    (∀ (δ : ℝ) (h : 0 < δ) (hu : δ ≤ 1/2),
      ∀ᵐ ω ∂spatialLaw (binary h hu) 5, firstReturn ω < 1) ∧
    (∀ k : ℕ, binaryMass 0 k = if k = 1 then 1 else 0) ∧
    (∀ w ∈ kestenTree Thin.line, w = spine Thin.line w.length) ∧
    (∀ᵐ δ ∂edgeStepLaw 5, firstReturn (Thin.sample δ) = 1) := by
  refine ⟨fun _ h hu ↦ transience (binary h hu),fun k ↦ ?_,
    fun w ↦ (Thin.line_mem w).mp,Thin.line_recurrent⟩
  by_cases hk : k = 0 <;> simp [binaryMass,hk]

end BRW.Merged
