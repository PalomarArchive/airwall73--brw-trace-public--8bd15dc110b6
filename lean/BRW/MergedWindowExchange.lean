module

public import BRW.MergedWindowLimit
public import BRW.MergedWindowCap
public import BRW.MergedStarExchange

@[expose] public section

/-! Pass the finite two-tree identity to the infinite spine for an
arbitrary bounded local test and a fixed radius cutoff. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Ports
open Simplified Cut
variable [ambientStar : StarDimension]
  {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}

theorem WindowTest.exchange (h : WindowTest Q t C Φ) (p : CriticalOffspring) :
    (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
      ∫⁻ ω, kestenValue (averageTest Φ) ω ∂spatialLaw p starDim := by
  apply tendsto_nhds_unique (h.limit p)
  apply (h.average.limit p).congr
  intro R
  unfold endpointMean
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun z _ ↦
    (BRW.Merged.Star.finite_exchange p z Φ h.measurable).symm)

theorem local_exchange (p : CriticalOffspring) (ht : 0 ≤ t) (hQ : latticeCube 0 t ⊆ Q)
    (hC : C ≠ ⊤) (hm : measurableTest Φ) (hb : ∀ u, Φ u ≤ C)
    (hl : ∀ D E A e, Agree Q D E → Φ ⟨D,A,e⟩ = Φ ⟨E,A,e⟩) :
    (∫⁻ ω, kestenValue (cap t Φ) ω ∂spatialLaw p starDim) =
      ∫⁻ ω, kestenValue (paperAverage (cap t Φ)) ω ∂spatialLaw p starDim := by
  rw [(window_cap ht hQ hC hm hb hl).exchange p]
  have he := kestenValue_average_eq_paperAverage p Set.univ (cap t Φ)
  have hu (Ψ : TestInput → ℝ≥0∞) : onObservation Set.univ Ψ = Ψ := by
    funext v
    simp [onObservation]
  simp_rw [hu] at he
  exact lintegral_congr_ae he

end BRW.Merged.Ports
