module

public import BRW.MergedWindowCompare
public import BRW.MergedEarlySum
import all BRW.ProofCutIntensity

@[expose] public section

/-! Integrate the coupled identity over the names and the pair choices.
This comparison is at a *fixed* spatial tree, so there is no need for
the couplings at different trees to be a measurable family. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut Annular
open private measurable_spineTest from BRW.ProofCutIntensity
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
  {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}
  (h : WindowTest Q t C Φ)

include h

theorem WindowTest.integrate (hc : Complete ω n Q) (hl : ∀ i ≥ n, spatialSpine 0 ω i ∉ Q)
    (hf : (G ω n).vertices.Finite) (hi : ∀ b, (bondTerminals (T ω) (site ω) b).Finite)
    (hm : ∀ i : Fin n, Measurable (fun X ↦ Φ (vacantRayTest ω n i X))) :
    vacantRaySum ω n Φ = kestenValue Φ ω := by
  have hfin : Measurable (fun X ↦ ∑ i : Fin n, Φ (vacantRayTest ω n i X)) :=
    Finset.measurable_sum _ fun i _ ↦ hm i
  have hinf : Measurable (fun Y ↦ ∑' i, Φ (test ω Y i)) :=
    Measurable.tsum fun i ↦ measurable_spineTest ω i h.measurable
  simp only [vacantRaySum,kestenValue,dite_eq_left hf,dite_eq_left hi]
  refine ((short_preserving hf hi).lintegral_comp hfin).symm.trans
    (Eq.trans ?_ ((long_preserving hf hi).lintegral_comp hinf))
  apply lintegral_congr_ae
  filter_upwards [(long_preserving hf hi).quasiMeasurePreserving.ae
    (treeRandomization_good _ _ hi)] with X hX
  exact h.pathwise X hc hl hX.1

theorem WindowTest.stabilize (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p starDim, ∀ᶠ n in atTop, earlySum Φ n ω = kestenValue Φ ω := by
  filter_upwards [jointCut_partition p, earlySum_eq p Φ h.measurable,
    Recurrence.spatial_spine_root_sides_finite_ae p starDim,
    finite_bondTerminals_ae p starDim_gt 0,eventual_complete p] with ω hp he hf hi hh
  filter_upwards [hh Q,eventually_gt_atTop 0] with n hn hn'
  cases n with
  | zero => exact (lt_irrefl _ hn').elim
  | succ n =>
    refine (he n).trans (h.integrate hn.1 hn.2 (hf _) hi ?_)
    intro i
    obtain ⟨q,⟨hr,hq,hh⟩,_⟩ := jointCut_edges hp n i
    exact (native_test_integral (z := position q.1.arrivalSite q.2.directions
      q.2.1.exitWord.dropLast) hq rfl hr i hh Φ h.measurable).1

end BRW.Merged.Ports
