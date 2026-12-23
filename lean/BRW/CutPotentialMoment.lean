module

public import BRW.CrossingPotentialConditional
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! Finiteness in Step 1 of Proposition 3.10 at radius zero. Testing the
cut identity by the reciprocal of the boundary conductance controls *all*
the star potentials with the same conditional random variable. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace BRW.Cut

def inverseBoundary (t : TestInput) : ℝ≥0∞ :=
  (cutConductance t.observations t.rootSide)⁻¹

/-- The finite forest integral obtained in the paper from the radius tail
and the bound on the intensity of trees that hit a cube. -/
def ForestInverseMoment {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree 5) : Prop :=
  (2 * 5 : ℝ≥0∞) / (p.μ 0)^2 *
    (∫⁻ t, ∫⁻ u, forestValue inverseBoundary t (view u) ∂ν ∂ordinarySpatialLaw p) < ⊤

theorem crossingPotential_finite_of_forestMoment {U : Type*} [MeasurableSpace U]
    {p : CriticalOffspring} {ν : Measure U} {view : U → SpatialTree 5}
    {Q : Measure (Observations 5)} {K : Observations 5 → Measure CutMark}
    (hCut : CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : PalmNormalized p ν view) (hDis : RepresentsCutIntensity p Q K)
    (hTest : measurableTest inverseBoundary) (hMoment : ForestInverseMoment p ν view) :
    ∀ᵐ D ∂Q, ∀ u, crossingPotential K D u ≠ ⊤ := by
  have hmass := hDis.setIntegral inverseBoundary hTest Set.univ MeasurableSet.univ
  have hon : onObservation Set.univ inverseBoundary = inverseBoundary := by
    funext t
    simp [onObservation]
  rw [hon, Measure.restrict_univ, hCut hView hPalm inverseBoundary hTest] at hmass
  have hfin : (∫⁻ D, conditionalCutMean K inverseBoundary D ∂Q) < ⊤ :=
    hmass.trans_lt hMoment
  filter_upwards [ae_lt_top' (hDis.measurable_mean _ hTest) hfin.ne] with D hd u
  apply ne_top_of_le_ne_top hd.ne
  apply lintegral_mono
  intro m
  change (if u ∈ m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0) ≤
    (cutConductance D m.rootSide)⁻¹
  split <;> simp

end BRW.Cut

namespace BRW.Cut

/-- The visit version of the forest moment in (far-cuts) at threshold zero.
The reciprocal of the visit count stays inside the eternal expectation. -/
def VisitForestInverseMoment (p : CriticalOffspring) : Prop :=
  cutFactor p * (∫⁻ t, visitForestValue p inverseBoundary t ∂ordinarySpatialLaw p) < ⊤

variable {p : CriticalOffspring} {Q : Measure (Observations 5)}
variable {K : Observations 5 → Measure CutMark}

/-- Disintegrate over the whole observation space, then apply the visit
cutting identity once to the same test. -/
theorem lintegral_conditionalCutMean_of_visitCut
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    (∫⁻ D, conditionalCutMean K Φ D ∂Q) =
      cutFactor p * ∫⁻ t, visitForestValue p Φ t ∂ordinarySpatialLaw p := by
  have h := hDis.setIntegral Φ hΦ Set.univ MeasurableSet.univ
  have hon : onObservation Set.univ Φ = Φ := by
    funext t
    simp [onObservation]
  rw [Measure.restrict_univ, hon] at h
  exact h.trans (hCut Φ hΦ)

/-- At threshold zero one finite conditional mean bounds the potentials
of all names on the same full-measure set (revised paper, lines 1101–1102). -/
theorem crossingPotential_finite_of_visitMoment
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hTest : measurableTest inverseBoundary) (hm : VisitForestInverseMoment p) :
    ∀ᵐ D ∂Q, ∀ u, crossingPotential K D u ≠ ⊤ := by
  have hfin : (∫⁻ D, conditionalCutMean K inverseBoundary D ∂Q) < ⊤ :=
    (lintegral_conditionalCutMean_of_visitCut hCut hDis hTest).trans_lt hm
  filter_upwards [ae_lt_top' (hDis.measurable_mean _ hTest) hfin.ne] with D hd u
  apply ne_top_of_le_ne_top hd.ne
  apply lintegral_mono
  intro m
  change (if u ∈ m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0) ≤
    (cutConductance D m.rootSide)⁻¹
  split <;> simp

end BRW.Cut
