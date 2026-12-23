module

public import BRW.SimplifiedBondCounts
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Projecting the conditional named spine current onto one physical input
bond before the displacement. All candidates with this projection are kept. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified
open Five Cut
open BRW.Cut (ExteriorGeometry candidatesAt directionMean forwardCrosses)
open private candidatesAt_finite exteriorGeometry_ae measurable_markDirection crossingTest_const_eq
  from BRW.ProofOutsideEstimate

/-- A nonnegative observable of finite mean is identified with its conditional
mean by its integrals on the observation events, including for an a.e. measurable version. -/
theorem condMean_of_setLIntegral {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure O} {view : Ω → O}
    (hv : MeasurePreserving view μ ν) {F : Ω → ℝ≥0∞} (hF : Measurable F)
    (hfin : (∫⁻ x, F x ∂μ) < ⊤) {g : O → ℝ≥0∞} (hg : AEMeasurable g ν)
    (hs : ∀ S, MeasurableSet S → (∫⁻ o in S, g o ∂ν) = ∫⁻ x in view ⁻¹' S, F x ∂μ) :
    (fun x ↦ (g (view x)).toReal) =ᵐ[μ]
      μ[fun x ↦ (F x).toReal | MeasurableSpace.comap view inferInstance] := by
  let H := hg.mk g
  have hH : Measurable H := hg.measurable_mk
  have eqv := hv.quasiMeasurePreserving.ae hg.ae_eq_mk
  have hset (S) (hS : MeasurableSet S) :
      (∫⁻ x in view ⁻¹' S, H (view x) ∂μ) = ∫⁻ x in view ⁻¹' S, F x ∂μ :=
    (hv.setLIntegral_comp_preimage hS hH).trans ((lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk.symm)).trans (hs S hS))
  have hHfin : (∫⁻ x, H (view x) ∂μ) < ⊤ := by simpa using (hset Set.univ MeasurableSet.univ).trans_lt (by simpa using hfin)
  have hHv : Measurable (fun x ↦ H (view x)) := hH.comp hv.measurable
  have heq : (fun x ↦ (g (view x)).toReal) =ᵐ[μ] (fun x ↦ (H (view x)).toReal) :=
    eqv.mono fun _ h ↦ congrArg ENNReal.toReal h
  refine heq.trans (ae_eq_condExp_of_forall_setIntegral_eq hv.measurable.comap_le
    (integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfin.ne) ?_ ?_ ?_)
  · exact fun _ _ _ ↦ (integrable_toReal_of_lintegral_ne_top hHv.aemeasurable hHfin.ne).integrableOn
  · rintro _ ⟨S,hS,rfl⟩ _
    rw [integral_toReal hHv.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hHv hHfin.ne)),
      integral_toReal hF.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hF hfin.ne)), hset _ hS]
  · exact (hH.ennreal_toReal.comp (comap_measurable view)).stronglyMeasurable.aestronglyMeasurable

/-- The physical directed cut mass is the conditional mean of the actual
directional count in the sampling space of the displaced current. -/
theorem conditional_bondCount (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (b : Bond) (d : Bool) :
    (fun t ↦ (conditionalCutMean K (bondTest b d) (shiftObservation t)).toReal) =ᵐ[shiftExperiment p]
      (shiftExperiment p)[fun t ↦ (bondCount b d t.1.1).toReal | shiftObservationSpace] := by
  apply condMean_of_setLIntegral (shiftExperiment_observation p) ((measurable_bondCount b d).comp (shiftExperiment_tree p).measurable)
  · exact ((shiftExperiment_tree p).lintegral_comp (measurable_bondCount b d)).trans_lt (bondCount_mean_lt_top p b d)
  · exact hK.measurable_mean _ (measurable_bondTest b d)
  · exact fun S hS ↦ bondCount_disintegration p hK b d hS

/-- Finite observed candidates projecting to a given simple bond. -/
theorem bondCandidates_finite {D : Observations 5} (hD : ExteriorGeometry D) (b : Bond) :
    {e : Candidate D | project e = b}.Finite := by
  apply ((candidatesAt_finite hD (bondEnds b).1).union (candidatesAt_finite hD (bondEnds b).2)).subset
  intro e he
  have hr : s(e.val.1.site,e.val.1.toward) = s((bondEnds b).1,(bondEnds b).2) := he.trans (bondEnds_mk b).symm
  rcases Sym2.eq_iff.mp hr with h | h
  · exact Or.inl (Or.inl h.1)
  · exact Or.inr (Or.inl h.1)

/-- On a single bond the conditional cut mass is the sum over the full
finite fibre of the named directional crossing masses. -/
theorem bondMean_eq_sum (K : CutIntensity) (D : Observations 5) (b : Bond) (d : Bool)
    (F : Finset (Candidate D)) (hF : ∀ e, e ∈ F ↔ project e = b) :
    conditionalCutMean K (bondTest b d) D = ∑ e ∈ F, directionMean K D e.val d := by
  let part (e : Candidate D) (m : CutMark) := crossingTest (fun _ ↦ e.val) d ⟨D,m.rootSide,m.edge⟩
  have he (m : CutMark) : bondTest b d ⟨D,m.rootSide,m.edge⟩ = ∑ e ∈ F, part e m := by
    by_cases hm : m.edge ∈ D.pairs ∧ m.edge.1.bond = b
    · let e : Candidate D := ⟨m.edge,hm.1⟩
      rw [sum_eq_single e]
      · simp [bondTest,part,crossingTest_const_eq,hm.1,hm.2,e]
      · intro j _ hje
        exact ite_eq_right (fun h ↦ hje (Subtype.ext h.1.symm))
      · exact fun h ↦ False.elim (h ((hF e).mpr hm.2))
    · have hbad : ¬(m.edge ∈ D.pairs ∧ m.edge.1.bond=b ∧ forwardCrosses m.rootSide m.edge d) :=
        fun h ↦ hm ⟨h.1,h.2.1⟩
      rw [bondTest,ite_eq_right hbad]
      symm; apply sum_eq_zero
      intro e he
      apply ite_eq_right
      rintro ⟨h,_⟩
      change m.edge = e.val at h
      exact hm (h.symm ▸ ⟨e.property,(hF e).mp he⟩)
  unfold conditionalCutMean
  simp_rw [he]
  exact lintegral_finsetSum _ fun e _ ↦ measurable_markDirection D e.val d

/-- Unconditioned signed spatial crossing count in the canonical bond orientation. -/
def signedBondCount (b : Bond) (ω : SpatialSample 5) : ℝ :=
  (bondCount b true ω).toReal - (bondCount b false ω).toReal

/-- On one full-measure event, every physical bond's conditional signed
crossing count equals the sum of the actual named candidate currents above it. -/
theorem projected_bond_current (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ t ∂shiftExperiment p, ∀ b : Bond,
      ∃ F : Finset (Candidate (shiftObservation t)), (∀ e, e ∈ F ↔ project e = b) ∧
        (shiftExperiment p)[fun t ↦ signedBondCount b t.1.1 | shiftObservationSpace] t =
          ∑ e ∈ F, current K (shiftObservation t) e := by
  let μ := shiftExperiment p
  let T (b : Bond) (d : Bool) (t : ShiftSample) := bondCount b d t.1.1
  have hT b d : Measurable (T b d) := (measurable_bondCount b d).comp (shiftExperiment_tree p).measurable
  have hf b d : (∫⁻ t, T b d t ∂μ) < ⊤ := ((shiftExperiment_tree p).lintegral_comp
    (measurable_bondCount b d)).trans_lt (bondCount_mean_lt_top p b d)
  have hi b d := integrable_toReal_of_lintegral_ne_top (hT b d).aemeasurable (hf b d).ne
  have hsub b := condExp_sub (hi b true) (hi b false) shiftObservationSpace
  have hfinite b d : ∀ᵐ D ∂observationLaw p, conditionalCutMean K (bondTest b d) D < ⊤ := by
    apply ae_lt_top' (hK.measurable_mean _ (measurable_bondTest b d))
    have h := bondCount_disintegration p hK b d MeasurableSet.univ
    simpa using (by simpa using h : (∫⁻ D, conditionalCutMean K (bondTest b d) D ∂observationLaw p) = ∫⁻ t, T b d t ∂μ).trans_lt (hf b d) |>.ne
  filter_upwards [(shiftExperiment_observation p).quasiMeasurePreserving.ae (exteriorGeometry_ae hK hn),
    ae_all_iff.mpr (fun b ↦ ae_all_iff.mpr (conditional_bondCount p hK b)),ae_all_iff.mpr hsub,
    (shiftExperiment_observation p).quasiMeasurePreserving.ae (ae_all_iff.mpr fun b ↦ ae_all_iff.mpr (hfinite b))] with t ht hc hs hh
  intro b
  let F := (bondCandidates_finite ht b).toFinset
  have hF e : e ∈ F ↔ project e = b := (bondCandidates_finite ht b).mem_toFinset
  refine ⟨F,hF,?_⟩
  have hval d : (conditionalCutMean K (bondTest b d) (shiftObservation t)).toReal =
      ∑ e ∈ F, (directionMean K (shiftObservation t) e.val d).toReal := by
    have he := bondMean_eq_sum K (shiftObservation t) b d F hF
    have hlt := he ▸ hh b d
    rw [he,ENNReal.toReal_sum fun e h ↦ (ENNReal.sum_lt_top.mp hlt e h).ne]
  calc
    _ = _ := hs b
    _ = (conditionalCutMean K (bondTest b true) (shiftObservation t)).toReal -
        (conditionalCutMean K (bondTest b false) (shiftObservation t)).toReal := congrArg₂ (·-·) (hc b true).symm (hc b false).symm
    _ = _ := by rw [hval,hval,← sum_sub_distrib]; rfl

end BRW.Simplified
