module

public import BRW.SimplifiedRouteExpansion
public import BRW.SimplifiedObservedRoutes
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import all BRW.ProofCutIntensity

@[expose] public section

/-! Identification of the candidate projection with the conditional signed
current of the displaced spatial spine, for its actual sampling law. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Cut Five
open BRW.Cut (Seed seedKernel codedObservation sampleCode)
open private measurable_codedObservation measurable_sampleCode from BRW.ProofCutIntensity

/-- Integrating out the independent last coordinate is conditioning on the first coordinate. -/
theorem condExp_sharedCoordinate {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A × B → ℝ} (hm : Measurable f) (hf : Integrable f (μ.prod ν)) :
    (fun q : A × B ↦ ∫ u, f (q.1,u) ∂ν) =ᵐ[μ.prod ν]
      (μ.prod ν)[f | MeasurableSpace.comap Prod.fst inferInstance] := by
  let g (a : A) := ∫ u, f (a,u) ∂ν
  have hg : StronglyMeasurable g := hm.stronglyMeasurable.integral_prod_right'
  have hi : Integrable (fun q : A × B ↦ g q.1) (μ.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hf.integral_prod_left
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ ↦ hi.integrableOn) ?_ (hg.comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable
  rintro _ ⟨S,hS,rfl⟩ _
  rw [← Set.prod_univ,setIntegral_prod _ hi.integrableOn,setIntegral_prod _ hf.integrableOn]
  simp [g]

/-- The inner shift average is a finite sum of raw signed counts times observed route means. -/
theorem shiftAverage_eq_sum (ω : SpatialSample 5) (hω : ∀ v : Site 5,
    {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (D : Observations 5) (z : Site 5) (i : Fin 5) :
    (∫ Z, displacedSpineFlow ω D Z z i ∂shiftLaw) =
      ∑ b ∈ routeInputs z, signedBondCount b ω * meanRoutedCrossing D b z i := by
  rw [integral_congr_ae (shiftLaw_mem_cube.mono fun Z hZ ↦ displacedSpineFlow_eq_sum ω hω D hZ z i),
    integral_finsetSum _ (fun b _ ↦ (integrable_routeValue D b z i).const_mul (signedBondCount b ω))]
  exact sum_congr rfl fun b _ ↦ integral_const_mul _ _

/-- Conditioning the inner shift average on the observed star network gives the actual current. -/
theorem conditionalSpineFlow_of_shiftAverage (p : CriticalOffspring) (z : Site 5) (i : Fin 5) :
    (shiftExperiment p)[fun t : ShiftSample ↦ ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw
      | shiftObservationSpace] =ᵐ[shiftExperiment p] (fun t ↦ conditionalSpineFlow p t z i) := by
  let base := (spatialLaw p 5) ⊗ₘ seedKernel
  let f (q : ShiftSample) := sampledCrossings q z i
  have ht : shiftObservationSpace ≤ MeasurableSpace.comap (Prod.fst : ShiftSample → SpatialSample 5 × Seed) inferInstance :=
    ((measurable_codedObservation.comp (measurable_sampleCode 0)).comp (comap_measurable Prod.fst)).comap_le
  have h := condExp_sharedCoordinate (μ := base) (ν := shiftLaw) (f := f)
    (measurable_sampledCrossings z i) (integrable_sampledCrossings p z i)
  exact (condExp_congr_ae (m := shiftObservationSpace) h).trans (condExp_condExp_of_le ht measurable_fst.comap_le)

/-- The average over the common vector remains integrable on the joint sample space. -/
theorem integrable_shiftAverage (p : CriticalOffspring) (z : Site 5) (i : Fin 5) :
    Integrable (fun t : ShiftSample ↦ ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw) (shiftExperiment p) := by
  let base := (spatialLaw p 5) ⊗ₘ seedKernel
  have hi : Integrable (fun t : ShiftSample ↦ sampledCrossings t z i) (base.prod shiftLaw) :=
    integrable_sampledCrossings p z i
  exact (measurePreserving_fst (μ := base) (ν := shiftLaw)).integrable_comp_of_integrable hi.integral_prod_left

/-- After the common shift is averaged out, conditional expectation can be
taken separately on each of the finitely many raw signed input counts. -/
theorem conditionalSpineFlow_eq_bondSum (p : CriticalOffspring) (z : Site 5) (i : Fin 5) :
    ∀ᵐ t ∂shiftExperiment p, conditionalSpineFlow p t z i = ∑ b ∈ routeInputs z,
      (shiftExperiment p)[fun q ↦ signedBondCount b q.1.1 | shiftObservationSpace] t *
        meanRoutedCrossing (shiftObservation t) b z i := by
  let μ := shiftExperiment p
  let c (b : Bond) (t : ShiftSample) := signedBondCount b t.1.1
  let g (b : Bond) (t : ShiftSample) := meanRoutedCrossing (shiftObservation t) b z i
  have hc b : Integrable (c b) μ := by
    apply (shiftExperiment_tree p).integrable_comp_of_integrable (g := signedBondCount b)
    exact (integrable_toReal_of_lintegral_ne_top (measurable_bondCount b true).aemeasurable
      (bondCount_mean_lt_top p b true).ne).sub (integrable_toReal_of_lintegral_ne_top
        (measurable_bondCount b false).aemeasurable (bondCount_mean_lt_top p b false).ne)
  have hg b : StronglyMeasurable[shiftObservationSpace] (g b) :=
    ((measurable_meanRoutedCrossing b z i).comp (comap_measurable shiftObservation)).stronglyMeasurable
  have hi b : Integrable (c b * g b) μ := (hc b).mul_bdd
    ((hg b).mono measurable_shiftObservation.comap_le).aestronglyMeasurable
    (ae_of_all _ fun t ↦ norm_meanRoutedCrossing_le (shiftObservation t) b z i)
  have hinner : (fun t : ShiftSample ↦ ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw)
      =ᵐ[μ] ∑ b ∈ routeInputs z, c b * g b := by
    filter_upwards [(shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5))] with t ht
    simpa only [Finset.sum_apply,Pi.mul_apply,c,g] using shiftAverage_eq_sum t.1.1 ht (shiftObservation t) z i
  have he := ((conditionalSpineFlow_of_shiftAverage p z i).symm.trans (condExp_congr_ae hinner)).trans
    (condExp_finsetSum (s := routeInputs z) (fun b _ ↦ hi b) shiftObservationSpace)
  have hp (b : Bond) := condExp_mul_of_stronglyMeasurable_right (m := shiftObservationSpace) (μ := μ)
    (f := c b) (g := g b) (hg b) (hi b) (hc b)
  filter_upwards [he,ae_all_iff.mpr hp] with t ht hh
  exact ht.trans (by simp only [Finset.sum_apply]; exact sum_congr rfl fun b _ ↦ hh b)

/-- The candidate series for one output bond groups exactly by its finite input fibres. -/
theorem displacedCurrent_eq_fibres (D : Observations 5) (J : Candidate D → ℝ) (z : Site 5) (i : Fin 5)
    (ha : ∀ e : Candidate D, dist (bondEnds (project e)).1 (bondEnds (project e)).2 ≤ 1)
    (F : Bond → Finset (Candidate D)) (hF : ∀ b e, e ∈ F b ↔ project e = b) :
    displacedCurrent D J z i = ∑ b ∈ routeInputs z, (∑ e ∈ F b, J e) * meanRoutedCrossing D b z i := by
  let S := (routeInputs z).biUnion F
  have hdis : (routeInputs z : Set Bond).PairwiseDisjoint F := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro e hea heb
    exact hab (((hF _ _).mp hea).symm.trans ((hF _ _).mp heb))
  unfold displacedCurrent
  rw [tsum_eq_sum (s := S) (fun e he ↦ ?_)]
  · rw [show S = (routeInputs z).biUnion F from rfl,sum_biUnion hdis]
    apply sum_congr rfl
    intro b _
    rw [sum_mul]
    exact sum_congr rfl fun e he ↦ by rw [(hF _ _).mp he]
  · apply mul_eq_zero_of_right
    exact not_ne_iff.mp fun h ↦ he (mem_biUnion.mpr ⟨project e,mean_mem_routeInputs D (ha e) h,(hF _ _).mpr rfl⟩)

/-- For the actual common vector and named observations, the conditional
current of the displaced spine equals the projection of the named spine
current simultaneously on all positive lattice bonds. -/
theorem conditionalSpineFlow_eq_displacedCurrent (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ t ∂shiftExperiment p, ∀ z i, conditionalSpineFlow p t z i =
      displacedCurrent (shiftObservation t) (current K (shiftObservation t)) z i := by
  filter_upwards [projected_bond_current p hK hn,ae_all_iff.mpr (fun z ↦ ae_all_iff.mpr
    (conditionalSpineFlow_eq_bondSum p z)),shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5))] with t ht he ha hf
  choose F hF hsum using ht
  have hdist (e : Candidate (shiftObservation t)) : dist (bondEnds (project e)).1 (bondEnds (project e)).2 ≤ 1 := by
    obtain ⟨u,_,_,hu⟩ := ha
    have hg : CandidateGeometry (shiftObservation t) := by
      rw [hu]; exact observeDraw_candidateGeometry (root_mem_ordinaryTree _) hf u.1 u.2
    exact (hg e).2
  intro z i
  rw [displacedCurrent_eq_fibres _ _ _ _ hdist F hF, he z i]
  exact sum_congr rfl fun b _ ↦ by rw [hsum b]

/-- The disintegration of the actual spine levels gives a normalized candidate
current whose common displacement is the conditional flow, with no extra
assumption on the offspring law. -/
theorem exists_displaced_current (p : CriticalOffspring) :
    ∃ K : CutIntensity, RepresentsCutIntensity p (observationLaw p) K ∧
      RootNormalized (observationLaw p) K ∧
        ∀ᵐ t ∂shiftExperiment p, ∀ z i, conditionalSpineFlow p t z i =
          displacedCurrent (shiftObservation t) (current K (shiftObservation t)) z i := by
  obtain ⟨K,hK,hn⟩ := exists_cutIntensity_reffree p
  exact ⟨K,hK,hn,conditionalSpineFlow_eq_displacedCurrent p hK hn⟩

end BRW.Simplified
