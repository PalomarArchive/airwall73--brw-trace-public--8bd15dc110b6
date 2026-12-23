module

public import BRW.ProofCuttingIdentityFinal
public import BRW.ProofCutIntensity
public import BRW.TransienceOfZhu
public import Batteries.Tactic.OpenPrivate
import all BRW.ProofOutsideEstimate
import all BRW.TransienceOfZhu
import all BRW.CrossingPotentialConditional

@[expose] public section

/-! Corollary 3.9. Average an arbitrary nonnegative test over the distinct
crossing pairs, with the observation and the root side held fixed. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Cut

section GeneralDimension
variable [ambientStar : StarDimension]

section Listing

open BRW.Cut (listed slotValue firstSlot forwardCrosses)
open private measurable_slotValue measurableSet_firstSlot tsum_listed measurableSet_crosses
  measurable_conductance_code measurable_cutConductance_code from BRW.ProofOutsideEstimate

attribute [local instance] outsideTerminalMeasurable outsideTerminalInhabited
  outsideNameInhabited outsideTerminalMeasurableEq outsideProductMeasurableEq

/-- Retain the first slot of each pair. Only the last field of the test
code changes, so the test may read the entire observation and root side. -/
theorem measurableTest_crossingSum {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    measurableTest (fun t ↦ crossingSum Φ t.observations t.rootSide) := by
  let pairs (z : TestCode) := z.2.2.2.1
  let side (z : TestCode) := z.2.2.2.2.1
  have hp : Measurable pairs := by unfold pairs; fun_prop
  have ha : Measurable side := by unfold side; fun_prop
  have ht : Measurable (fun z : TestCode ↦ z.2.1) := by fun_prop
  let P (z : TestCode) (e : NamedEdge starDim) :=
    forwardCrosses (listed (side z)) e true ∨ forwardCrosses (listed (side z)) e false
  let f (z : TestCode) (e : NamedEdge starDim) :=
    ((decodeTest z).observations.conductance e : ℝ≥0∞) *
      Φ ⟨(decodeTest z).observations, (decodeTest z).rootSide, e⟩
  have hsum (z : TestCode) :
      crossingSum Φ (decodeTest z).observations (decodeTest z).rootSide =
        ∑' n : ℕ, if firstSlot (pairs z) n ∧ P z (slotValue (pairs z n))
          then f z (slotValue (pairs z n)) else 0 := by
    refine (tsum_listed (pairs z) (P z) (f z)).trans ?_
    apply tsum_congr
    intro n
    split_ifs <;> rfl
  change Measurable (fun z : TestCode ↦
    crossingSum Φ (decodeTest z).observations (decodeTest z).rootSide)
  simp_rw [hsum]
  apply Measurable.tsum
  intro n
  have he := measurable_slotValue.comp ((measurable_pi_apply n).comp hp)
  have hr : Measurable (fun z : TestCode ↦ z.2.2.1) := by fun_prop
  have hcode : Measurable (fun z : TestCode ↦
      (z.1, z.2.1, z.2.2.1, pairs z, side z, slotValue (pairs z n)) : TestCode → TestCode) :=
    measurable_fst.prodMk (ht.prodMk (hr.prodMk (hp.prodMk (ha.prodMk he))))
  exact Measurable.ite ((measurableSet_firstSlot hp n).inter
    ((measurableSet_crosses ha he true).union (measurableSet_crosses ha he false)))
    ((measurable_conductance_code ht he).mul (hΦ.comp hcode)) measurable_const

/-- The existing total extension keeps the input test at zero or infinite κ. -/
theorem measurableTest_average {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    measurableTest (averageTest Φ) := by
  exact Measurable.ite ((measurableSet_eq_fun measurable_cutConductance_code measurable_const).union
    (measurableSet_eq_fun measurable_cutConductance_code measurable_const)) hΦ
    (measurable_cutConductance_code.inv.mul (measurableTest_crossingSum hΦ))

/-- The paper uses zero at κ = 0. At κ = ∞ the reciprocal already vanishes. -/
def paperAverage (Φ : TestInput → ℝ≥0∞) (t : TestInput) : ℝ≥0∞ :=
  let κ := cutConductance t.observations t.rootSide
  if κ = 0 then 0 else κ⁻¹ * crossingSum Φ t.observations t.rootSide

theorem measurableTest_paperAverage {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    measurableTest (paperAverage Φ) :=
  Measurable.ite (measurableSet_eq_fun measurable_cutConductance_code measurable_const)
    measurable_const (measurable_cutConductance_code.inv.mul (measurableTest_crossingSum hΦ))

end Listing

open private cutConductance_actual from BRW.TransienceOfZhu

/-- Simultaneously at all actual spine levels, κ is positive and finite.
This comparison does not require any integrability of the test. -/
theorem kestenValue_average_eq_paperAverage (p : CriticalOffspring)
    (s : Set (Observations starDim)) (Φ : TestInput → ℝ≥0∞) :
    kestenValue (onObservation s (averageTest Φ)) =ᵐ[spatialLaw p starDim]
      kestenValue (onObservation s (paperAverage Φ)) := by
  filter_upwards [finite_bondTerminals_ae p starDim_gt (0 : Site starDim),
    Recurrence.spatial_spine_root_sides_finite_ae p starDim] with ω hf hroot
  unfold kestenValue
  rw [dite_eq_left hf, dite_eq_left hf]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (Five.TreeSet ω) (Five.SiteMap ω) hf,
    namedSpineEdge_crossing_ae ω hf] with z hz hspine
  apply tsum_congr
  intro n
  obtain ⟨h₀, hTop⟩ := cutConductance_actual z hf hz.1 n (hroot n) (hspine n)
  change onObservation s (averageTest Φ)
      ⟨Five.observed ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩ =
    onObservation s (paperAverage Φ)
      ⟨Five.observed ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩
  simp only [onObservation, averageTest, paperAverage, h₀, hTop, or_self, ite_false]

open private measurable_onObservation from BRW.CrossingPotentialConditional

/-- The averaged spine test has the original forest numerator. The sum
over W(T,U) and the name/completion integral are both in `forestValue`.
Each eternal sample carries exactly one reciprocal, outside that sum. -/
theorem exchange_onObservation_visits {p : CriticalOffspring} (hCut : VisitCutIdentity p)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ ω, kestenValue (onObservation s (averageTest Φ)) ω ∂spatialLaw p starDim) =
      cutFactor p * ∫⁻ t, atStarts p (Ord.radiusNat t) (fun x ω ↦
        invVisits (Ord.radiusNat t) (eternalTree x ω) *
          forestValue (onObservation s Φ) t (eternalTree x ω)) ∂ordinarySpatialLaw p := by
  rw [hCut _ (measurable_onObservation hs (measurableTest_average hΦ))]
  simp_rw [← visitForestValue_onObservation_average p s Φ]
  rfl

/-- Localized Corollary 3.9 with the paper's convention, for every
measurable nonnegative test. Both sides use the same visit integral. -/
theorem exchange_onObservation_visits_paper (p : CriticalOffspring)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ)
    {s : Set (Observations starDim)} (hs : MeasurableSet s) :
    (∫⁻ ω, kestenValue (onObservation s Φ) ω ∂spatialLaw p starDim) =
    ∫⁻ ω, kestenValue (onObservation s (paperAverage Φ)) ω ∂spatialLaw p starDim := by
  have hCut := cuttingIdentity_visits p
  exact (hCut _ (measurable_onObservation hs hΦ)).trans
    ((exchange_onObservation_visits hCut hΦ hs).symm.trans
      (lintegral_congr_ae (kestenValue_average_eq_paperAverage p s Φ)))

/-- Equation (cutaverage) on the full observation space. -/
theorem exchange_visits (p : CriticalOffspring)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
      ∫⁻ ω, kestenValue (paperAverage Φ) ω ∂spatialLaw p starDim := by
  have huniv (Ψ : TestInput → ℝ≥0∞) : onObservation Set.univ Ψ = Ψ := by
    funext t
    simp [onObservation]
  simpa only [huniv] using exchange_onObservation_visits_paper p hΦ MeasurableSet.univ

theorem conditional_exchange_visits {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} [IsProbabilityMeasure Q]
    {K : Observations starDim → Measure CutMark}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    conditionalCutMean K Φ =ᵐ[Q] conditionalCutMean K (averageTest Φ) :=
  conditional_exchange_of_visitCut hCut hDis hΦ (measurableTest_average hΦ)

theorem conditional_exchange_visits_paper {p : CriticalOffspring}
    {Q : Measure (Observations starDim)} [IsProbabilityMeasure Q]
    {K : Observations starDim → Measure CutMark} (hDis : RepresentsCutIntensity p Q K)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    conditionalCutMean K Φ =ᵐ[Q] conditionalCutMean K (paperAverage Φ) := by
  have hAvg := measurableTest_paperAverage hΦ
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hDis.measurable_mean _ hΦ) (hDis.measurable_mean _ hAvg)
  intro s hs _
  rw [hDis.setIntegral _ hΦ s hs, hDis.setIntegral _ hAvg s hs]
  exact exchange_onObservation_visits_paper p hΦ hs

end GeneralDimension

open private gradientRegularity_of_represents from BRW.TransienceOfZhu

/-- The actual, root-normalized conditional current with its gradient
identity. Finiteness is needed only at the two endpoints being compared. -/
theorem exists_spineCurrent_reffree (p : CriticalOffspring) :
    ∃ K : Five.CutIntensity, RepresentsCutIntensity p (Five.observationLaw p) K ∧
      RootNormalized (Five.observationLaw p) K ∧ GradientRegularity (Five.observationLaw p) K ∧
      ∀ᵐ D ∂Five.observationLaw p, ∀ e ∈ D.pairs, crossingPotential K D e.1.carrier ≠ ⊤ →
        crossingPotential K D e.2.carrier ≠ ⊤ →
        spineCurrent K D e = (D.conductance e : ℝ) *
          ((crossingPotential K D e.1.carrier).toReal -
           (crossingPotential K D e.2.carrier).toReal) := by
  obtain ⟨K, hDis, hNorm⟩ := exists_cutIntensity_reffree p
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hReg := gradientRegularity_of_represents hDis hNorm
  exact ⟨K, hDis, hNorm, hReg, cutGradient_ae_of_visitCut (cuttingIdentity_visits p) hDis hReg⟩

end BRW.Cut

namespace BRW.Five

open Cut
open private gradientRegularity_of_represents from BRW.TransienceOfZhu

/-- On any observation event the selected directional count is bounded by
its indicator. Disintegrate this inequality before taking the signed difference. -/
private theorem crossingMean_le_one_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K)
    {select : Observations 5 → NamedEdge 5} {dir : Bool}
    (hm : measurableTest (crossingTest select dir)) :
    ∀ᵐ D ∂Q, conditionalCutMean K (crossingTest select dir) D ≤ 1 := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (g := fun _ ↦ 1)
    (hDis.measurable_mean _ hm) ?_
  intro s hs _
  rw [hDis.setIntegral _ hm s hs, setLIntegral_one, observation_marginal_of_rootNormalized hDis hNorm hs]
  apply lintegral_mono
  intro ω
  change kestenValue (onObservation s (crossingTest select dir)) ω ≤ observationGivenTree ω s
  unfold kestenValue observationGivenTree
  by_cases hf : FiniteFibers ω
  · rw [dite_eq_left hf, dite_eq_left hf, Measure.map_apply (measurable_observed ω) hs,
      ← lintegral_indicator_one (measurable_observed ω hs)]
    apply lintegral_mono_ae
    filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with z hz
    let D := observed ω z
    change (∑' n, onObservation s (crossingTest select dir)
      ⟨D, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩) ≤
        (observed ω ⁻¹' s).indicator 1 z
    rw [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    by_cases h : D ∈ s
    · rw [ite_eq_left h]
      simp only [onObservation, h, ite_true]
      change (∑' n, crossingTest (fun _ ↦ select D) dir
        ⟨D, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩) ≤ 1
      rw [spineCrossingCount_eq_indicator ω z.1 hz.1 D (select D) dir]
      split <;> simp
    · simp [onObservation, h]
  · rw [dite_eq_right hf]
    exact zero_le

/-- The countable selectors cover all candidates on a single event. -/
private theorem abs_current_le_one_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ e : Candidate D, |current K D e| ≤ 1 := by
  obtain ⟨select, hcover, htests⟩ := (gradientRegularity_of_represents hDis hNorm).tests
  have hboth : ∀ᵐ D ∂Q, ∀ n dir,
      conditionalCutMean K (crossingTest (select n) dir) D ≤ 1 :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun dir ↦
      crossingMean_le_one_ae hDis hNorm (htests n dir).1
  filter_upwards [hcover, hboth] with D hc hd e
  obtain ⟨n, hn⟩ := hc e.val e.property
  have h (dir : Bool) :
      (conditionalCutMean K (crossingTest (select n) dir) D).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hd n dir)
  unfold current spineCurrent
  rw [← hn]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h true),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h false)⟩

section ObservationLists

open private measurable_terminalStar measurable_toward measurable_listedEncard ncard_eq_floor
  from BRW.ProofOutsideEstimate

attribute [local instance] BRW.edgeTerminalMeasurable BRW.edgeTerminalInhabited
  BRW.edgeTerminalMeasurableEq Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

-- Both counts refer to distinct records in the observation, even when
-- the listing repeats a pair or two pairs have the same star endpoints.
private theorem measurableSet_bondCounts (b : Bond) :
    MeasurableSet {D : Observations 5 | (D.edgesOn b).Finite ∧
      2 * (D.edgesOn b).ncard ≤ (D.terminalsOn b).ncard} := by
  let D (z : TestCode) := (decodeTest z).observations
  have hb : MeasurableSet {t : NamedTerminal 5 | t.bond = b} :=
    (Set.to_countable {p : Site 5 × Site 5 | s(p.1, p.2) = b}).measurableSet.preimage
      ((measurable_snd.comp measurable_terminalStar).prodMk measurable_toward)
  have hp : Measurable (fun z : TestCode ↦ (((D z).edgesOn b).encard : ℝ≥0∞)) :=
    measurable_listedEncard (a := fun z : TestCode ↦ z.2.2.2.1) (by fun_prop)
      (P := fun _ e ↦ e.1.bond = b) (hb.preimage (measurable_fst.comp measurable_snd))
  have ht : Measurable (fun z : TestCode ↦ (((D z).terminalsOn b).encard : ℝ≥0∞)) :=
    measurable_listedEncard (a := fun z : TestCode ↦ z.2.1) (by fun_prop)
      (P := fun _ t ↦ t.bond = b) (hb.preimage measurable_snd)
  change MeasurableSet {z : TestCode | ((D z).edgesOn b).Finite ∧
    2 * ((D z).edgesOn b).ncard ≤ ((D z).terminalsOn b).ncard}
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simpa only [ENat.toENNReal_lt_top, Set.encard_lt_top_iff] using
      measurableSet_lt hp (measurable_const (a := ⊤))
  · simp_rw [ncard_eq_floor]
    exact measurableSet_le (measurable_const.mul (Nat.measurable_floor.comp hp.ennreal_toReal))
      (Nat.measurable_floor.comp ht.ennreal_toReal)

open BRW.Cut (listed slotValue firstSlot)
open private measurable_slotValue measurableSet_firstSlot tsum_listed exteriorGeometry_ae
  from BRW.ProofOutsideEstimate
open BRW (candidateSlots)
open private measurable_candidateSlots listed_candidateSlots measurable_edgeTests
  measurable_observedConductance from BRW.TransienceOfZhu

/-- Measurability of the full weighted energy in Lemma 4.10, including
the core. Count each named candidate at its first slot, using the two
conditional directional means directly. -/
theorem aemeasurable_weightedCurrentEnergy {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    AEMeasurable (fun D ↦ ∑' e : Candidate D, ENNReal.ofReal
      (weight (project e) * current K D e ^ 2 / conductance D e)) Q := by
  let u (D : Observations 5) (e : NamedEdge 5) :=
    ENNReal.ofReal (weight e.1.bond * spineCurrent K D e ^ 2 / (D.conductance e : ℝ))
  let edge (n : ℕ) (D : Observations 5) := slotValue (candidateSlots D n)
  let f (D : Observations 5) := ∑' n : ℕ,
    {D | firstSlot (candidateSlots D) n}.indicator (fun D ↦ u D (edge n D)) D
  have hf : AEMeasurable f Q := by
    apply AEMeasurable.tsum
    intro n
    have he : Measurable (edge n) :=
      measurable_slotValue.comp ((measurable_pi_apply n).comp measurable_candidateSlots)
    have hm (dir : Bool) :=
      (hDis.measurable_mean _ (measurable_edgeTests he dir).1).ennreal_toReal
    have hJ : AEMeasurable (fun D ↦ spineCurrent K D (edge n D)) Q := (hm true).sub (hm false)
    have hc := (measurable_observedConductance he).aemeasurable (μ := Q)
    have hsites := (measurable_snd.comp measurable_terminalStar).prodMk measurable_toward
    have hw := (measurable_of_countable (fun xy : Site 5 × Site 5 ↦ weight s(xy.1, xy.2))).comp
      (hsites.comp (measurable_fst.comp he))
    exact ((hw.aemeasurable.mul (hJ.pow_const 2)).div hc).ennreal_ofReal.indicator
      (measurableSet_firstSlot measurable_candidateSlots n)
  apply hf.congr
  filter_upwards [exteriorGeometry_ae hDis hNorm] with D hD
  have hsum := tsum_listed (candidateSlots D) (fun _ ↦ True) (u D)
  rw [listed_candidateSlots hD, Set.sep_true] at hsum
  change f D = ∑' e : D.pairs, u D e.val
  simpa only [f, edge, Set.indicator_apply, Set.mem_ofPred_eq, and_true] using hsum.symm

end ObservationLists

private theorem bondCounts_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ b : Bond, (D.edgesOn b).Finite ∧
      2 * (D.edgesOn b).ncard ≤ (D.terminalsOn b).ncard := by
  refine ae_all_iff.mpr fun b ↦ ?_
  have hbad : MeasurableSet {D : Observations 5 | ¬ ((D.edgesOn b).Finite ∧
      2 * (D.edgesOn b).ncard ≤ (D.terminalsOn b).ncard)} := (measurableSet_bondCounts b).compl
  rw [ae_iff, observation_marginal_of_rootNormalized hDis hNorm hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
  rw [observationGivenTree, dite_eq_left (show FiniteFibers ω from hf),
    Measure.map_apply (measurable_observed ω) hbad]
  have hdraw : ∀ᵐ z ∂drawLaw ω hf, ((observed ω z).edgesOn b).Finite ∧
      2 * ((observed ω z).edgesOn b).ncard ≤ ((observed ω z).terminalsOn b).ncard := by
    filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf] with z hz
    have hcount : ((observed ω z).terminalsOn b).ncard = bondTerminalNumber (TreeSet ω) (SiteMap ω) b :=
      observed_terminal_count (SiteMap ω) (root_mem_ordinaryTree _) z.1 hz.1 (drawPairs z.2) b
    have hedges : (observed ω z).edgesOn b = (observedEdgesOn (SiteMap ω) z.1 z.2 b : Set _) :=
      observeDraw_edgesOn (SiteMap ω) (root_mem_ordinaryTree _) z.1 z.2 b
    rw [hcount, hedges, Set.ncard_coe_finset]
    have hsub : (observedEdgesOn (SiteMap ω) z.1 z.2 b).card ≤ (z.2 b).card := Finset.card_image_le
    exact ⟨Finset.finite_toSet _, (Nat.mul_le_mul_left 2 hsub).trans
      (two_mul_draw_card_le (SiteMap ω) z.2 b (hf b) (hz.2 b).1.1 (hz.2 b).1.2)⟩
  exact ae_iff.mp hdraw

/-- Lemma 4.10, the bound for every finite family of copies of one bond.
Each copy uses two terminals and has conductance 4 N_b. -/
theorem singleBond_currentEnergy_le {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : Cut.RepresentsCutIntensity p Q K)
    (hNorm : Cut.RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ (b : Bond) (F : Finset (Candidate D)), (∀ e ∈ F, project e = b) →
      (∑ e ∈ F, current K D e ^ 2 / conductance D e) ≤ (1 : ℝ)/8 := by
  filter_upwards [abs_current_le_one_ae hDis hNorm, bondCounts_ae hDis hNorm] with D hJ hb b F hF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  let N := (D.terminalsOn b).ncard
  have hcard : F.card ≤ (D.edgesOn b).ncard := by
    rw [← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun e he ↦ ⟨e.property, hF e he⟩)
      Subtype.val_injective.injOn (hb b).1
  have hsize : 2 * F.card ≤ N := (Nat.mul_le_mul_left 2 hcard).trans (hb b).2
  have hpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by decide) (Finset.card_pos.mpr hne)) hsize
  calc
    _ ≤ ∑ _e ∈ F, 1 / (4 * (N : ℝ)) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hc : conductance D e = 4 * (N : ℝ) := by
        have heq : e.val.1.bond = b := hF e he
        simp only [conductance, Observations.conductance, heq, Nat.cast_mul, Nat.cast_ofNat, N]
      rw [hc]
      exact div_le_div_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr (hJ e)) (by positivity)
    _ = (F.card : ℝ) / (4 * N) := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * (N : ℝ))).mpr
      linarith [show 2 * (F.card : ℝ) ≤ (N : ℝ) by exact_mod_cast hsize]

end BRW.Five
