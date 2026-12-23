module

public import BRW.ObservationMeasurabilityFive

@[expose] public section

/-! The observed law is the mixture of the project's actual, tree-dependent
name and matching randomizations. The mass on exceptional trees can be set
to zero because Lemma 2.1 makes all bond fibers finite almost surely. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical
namespace BRW.Five

variable [ambientStar : StarDimension]

abbrev TreeSet (ω : SpatialSample starDim) : Set (List ℕ) := kestenTree ω.1
abbrev SiteMap (ω : SpatialSample starDim) := position 0 ω.2
abbrev Draw (ω : SpatialSample starDim) := TreeNames (TreeSet ω) × BondDraw (TreeSet ω) (SiteMap ω)
abbrev FiniteFibers (ω : SpatialSample starDim) := ∀ b, (bondTerminals (TreeSet ω) (SiteMap ω) b).Finite
abbrev drawLaw (ω : SpatialSample starDim) (hf : FiniteFibers ω) :=
  treeRandomization (TreeSet ω) (SiteMap ω) hf

def observed (ω : SpatialSample starDim) (z : Draw ω) : Observations starDim :=
  observeDraw (SiteMap ω) (root_mem_ordinaryTree _) z.1 z.2

theorem measurable_observed (ω : SpatialSample starDim) : Measurable (observed ω) :=
  Cut.measurable_observeDraw (SiteMap ω) _

def observationGivenTree (ω : SpatialSample starDim) : Measure (Observations starDim) :=
  if hf : FiniteFibers ω then (drawLaw ω hf).map (observed ω) else 0

def observationLaw (p : CriticalOffspring) : Measure (Observations starDim) :=
  (spatialLaw p starDim).bind observationGivenTree

theorem observationLaw_probability {p : CriticalOffspring}
    (hm : AEMeasurable observationGivenTree (spatialLaw p starDim)) :
    IsProbabilityMeasure (observationLaw p) := by
  constructor
  rw [observationLaw, Measure.bind_apply MeasurableSet.univ hm]
  calc
    _ = ∫⁻ _ : SpatialSample starDim, 1 ∂spatialLaw p starDim := by
      apply lintegral_congr_ae
      filter_upwards [finite_bondTerminals_ae p starDim_gt 0] with ω hf
      rw [observationGivenTree, dite_eq_left (show FiniteFibers ω from hf),
        Measure.map_apply (measurable_observed ω) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    _ = 1 := by simp

/-- Pull back an almost sure observation property to almost every actual draw.
The property itself need not be a measurable set. -/
theorem ae_draw_of_ae_observation {p : CriticalOffspring}
    (hm : AEMeasurable observationGivenTree (spatialLaw p starDim)) {P : Observations starDim → Prop}
    (hP : ∀ᵐ D ∂observationLaw p, P D) :
    ∀ᵐ ω ∂spatialLaw p starDim, ∀ hf : FiniteFibers ω, ∀ᵐ z ∂drawLaw ω hf, P (observed ω z) := by
  filter_upwards [Measure.ae_ae_of_ae_bind hm hP] with ω hω hf
  rw [observationGivenTree, dite_eq_left hf] at hω
  exact ae_of_ae_map (measurable_observed ω).aemeasurable hω

end BRW.Five
