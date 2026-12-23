module

public import BRW.MergedPortBox
public import BRW.MergedLocalFiniteness

@[expose] public section

/-! One full-measure event suffices for all finite spatial windows.
A bound on word lengths controls the retained vertices and all later cuts. -/

open MeasureTheory Filter LatticeProb

namespace BRW.Merged.Ports
variable [ambientStar : StarDimension]

theorem eventual_complete (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p starDim, ∀ Q : Region, ∀ᶠ n in atTop,
      Complete ω n Q ∧ ∀ i ≥ n, spatialSpine 0 ω i ∉ Q := by
  filter_upwards [finite_boxes_and_escape p starDim_gt 0] with ω h
  intro Q
  obtain ⟨N,hN⟩ := ((h.1 Q).image List.length).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  constructor
  · intro w hw hx
    refine ⟨hw,?_⟩
    intro hp
    have hu : w.length ≤ N := hN ⟨w,⟨hw,hx⟩,rfl⟩
    have hl := hp.length_le
    rw [length_spine] at hl
    omega
  · intro i hi hv
    exact (hn.trans_le hi).not_ge
      (hN ⟨spine ω.1 i,⟨spine_mem_kestenTree _ _,hv⟩,length_spine _ _⟩)

end BRW.Merged.Ports
