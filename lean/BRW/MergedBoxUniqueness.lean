module

public import BRW.MergedBoxRecovery

@[expose] public section

/-! Finite measures with densities on observations are determined by
their integrals on finite spatial boxes. Only the first integral needs
a separate finiteness bound. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut Five BRW.Merged.Star
variable [ambientStar : StarDimension] {p : CriticalOffspring}

theorem determined {f g : Observations starDim → ℝ≥0∞}
    (hf : AEMeasurable f (observationLaw p)) (hg : AEMeasurable g (observationLaw p))
    (hb : (∫⁻ D, f D ∂observationLaw p) < ⊤)
    (he : ∀ s, Cylinder s →
      (∫⁻ D in s, f D ∂observationLaw p) = ∫⁻ D in s, g D ∂observationLaw p) :
    f =ᵐ[observationLaw p] g := by
  let _ := observation_probability_of_rootNormalized (represents p) (normalized p)
  let ν (u : Observations starDim → ℝ≥0∞) := ((observationLaw p).withDensity u).map Frame.mk
  have read (u : Observations starDim → ℝ≥0∞) {s : Set Frame} (h : MeasurableSet s) :
      ν u s = ∫⁻ D in Frame.mk ⁻¹' s, u D ∂observationLaw p := by
    unfold ν
    rw [Measure.map_apply measurable_frame h,
      withDensity_apply u (measurable_frame h)]
  have hfin : IsFiniteMeasure (ν f) := by
    constructor
    rw [read _ MeasurableSet.univ,Set.preimage_univ,Measure.restrict_univ]
    exact hb
  have hh : ν f = ν g := by
    apply ext_of_generate_finite generators rfl generators_pi
    · intro s hs
      have hm : MeasurableSet s := frame_hit hs
      rw [read _ hm,read _ hm]
      exact he _ hs
    · rw [read _ MeasurableSet.univ,read _ MeasurableSet.univ,Set.preimage_univ]
      exact he _ universal
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hf hg
  intro s hs _
  obtain ⟨b,hm,he⟩ := version p hs
  rw [Measure.restrict_congr_set he,← read f hm,← read g hm,hh]

end BRW.Merged.Ports
