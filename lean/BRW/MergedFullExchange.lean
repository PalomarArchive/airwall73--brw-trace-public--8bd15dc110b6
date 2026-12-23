module

public import BRW.MergedSpineAverage

@[expose] public section

/-! Proposition 4.3 via the finite endpoint law. The same argument
gives conditional exchange on every measurable observation event.
The boundary average below uses exactly the convention of the paper. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five

section
variable [ambientStar : StarDimension]

theorem endpoint_exchange_on (p : CriticalOffspring)
    {Φ : TestInput → ℝ≥0∞} (hm : measurableTest Φ)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ ω, kestenValue (onObservation s Φ) ω ∂spatialLaw p starDim) =
    ∫⁻ ω, kestenValue (onObservation s (paperAverage Φ)) ω ∂spatialLaw p starDim := by
  refine Eq.trans ?_ (lintegral_congr_ae (kestenValue_average_eq_paperAverage p s Φ))
  rw [← (represents p).setIntegral _ hm s hs,
    ← (represents p).setIntegral _ (measurableTest_average hm) s hs]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((conditional_endpoint_exchange p).mono fun _ h ↦ h Φ))

end

theorem endpoint_exchange (p : CriticalOffspring) (d : ℕ) (hd : 5 ≤ d) :
    letI : StarDimension := ⟨d,hd⟩
    ∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
      (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
        ∫⁻ ω, kestenValue (paperAverage Φ) ω ∂spatialLaw p starDim := by
  let : StarDimension := ⟨d,hd⟩
  intro Φ hm
  have hu (Ψ : TestInput → ℝ≥0∞) : onObservation Set.univ Ψ = Ψ := by
    funext u
    simp [onObservation]
  simpa only [hu] using endpoint_exchange_on p hm MeasurableSet.univ

end BRW.Merged.Star
