module

public import BRW.MergedWindowStable
public import BRW.MergedWindowBound
public import BRW.MergedAnnularStable

@[expose] public section

/-! Annular convergence for the original endpoint law and the actual
Kesten law. Both use one observation per tree for all the cuts. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Ports
open Simplified Cut Annular
variable [ambientStar : StarDimension]
  {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}

def endpointMean (p : CriticalOffspring) (R : ℕ) (Φ : TestInput → ℝ≥0∞) :=
  (annulusGreen R (0 : Site starDim))⁻¹ *
    ∑ z ∈ spineAnnulus starDim R, vacantPathIntegral p z Φ

theorem endpointMean_eq (p : CriticalOffspring) (R : ℕ) (hm : measurableTest Φ) :
    endpointMean p R Φ = average p R (earlySum Φ) := by
  rw [average_eq p (fun n ↦ (earlySum_early Φ n).measurable) R]
  unfold endpointMean
  congr 1
  refine sum_congr rfl fun z _ ↦ tsum_congr fun n ↦ ?_
  exact lintegral_congr_ae (ae_restrict_of_ae ((earlySum_eq p Φ hm).mono fun _ h ↦ (h n).symm))

theorem WindowTest.limit (h : WindowTest Q t C Φ) (p : CriticalOffspring) :
    Tendsto (fun R ↦ endpointMean p R Φ) atTop
      (𝓝 (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim)) := by
  have hs : Stable p (earlySum Φ) (fun ω ↦ C * visits (latticeCube 0 t) ω)
      (kestenValue Φ) := by
    refine ⟨earlySum_early Φ,measurable_const.mul (measurable_visits _),
      h.square p,?_,h.stabilize p⟩
    filter_upwards [earlySum_eq p Φ h.measurable] with ω he n
    cases n with
    | zero => simp [earlySum]
    | succ n => exact (he n).trans_le (h.total ω (n+1))
  simp_rw [endpointMean_eq p _ h.measurable]
  exact hs.limit starDim_gt

end BRW.Merged.Ports
