module

public import BRW.SimplifiedConditionalFlow
import all BRW.ProofOutsideEstimate
import all BRW.ProofTelescopeEstimate
import all BRW.OrdinaryPoint
import all BRW.ProofCutIntensity

@[expose] public section

/-! Conditional crossings of a *physical* input bond in §5.3. The two
directions are counted before subtraction, so repeated visits to the
same lattice edge are retained even when their named candidates differ. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified
open Five Cut
open BRW.Cut (forwardCrosses listed terminalStar actualMark namedSpineStar)
open private measurableSet_crosses measurableSet_listed measurable_terminalStar measurable_toward
  namedSpineStar_parent namedSpineStar_child spine_carrier_sides from BRW.ProofOutsideEstimate
attribute [local instance] outsideTerminalMeasurable outsideTerminalInhabited outsideTerminalMeasurableEq outsideProductMeasurableEq
open private measurable_spatialSpine from BRW.ProofTelescopeEstimate
open private green_real from BRW.OrdinaryPoint
open BRW.Cut (Seed seedKernel sampleCode codedObservation listedObservationGivenTree)
open private measurable_sampleCode measurable_codedObservation listedObservationGivenTree_eq
  from BRW.ProofCutIntensity

/-- Contribution of one spatial spine step to a given direction of a physical bond. -/
def bondFlag (b : Bond) (forward : Bool) (a v : Site 5) : ℝ≥0∞ :=
  if s(a,v) = b ∧ decide (a = (bondEnds b).1) = forward then 1 else 0

/-- The unconditioned number of traversals of the specified bond in one direction. -/
def bondCount (b : Bond) (forward : Bool) (ω : SpatialSample 5) : ℝ≥0∞ :=
  ∑' n, bondFlag b forward (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1))

/-- The directional count is measurable on the Kesten sample. -/
theorem measurable_bondCount (b : Bond) (f : Bool) : Measurable (bondCount b f) :=
  Measurable.tsum fun n ↦ (measurable_of_countable (Function.uncurry (bondFlag b f))).comp
    ((measurable_spatialSpine n).prodMk (measurable_spatialSpine (n+1)))

/-- Each traversal starts at an endpoint. The expected number of traversals is finite. -/
theorem bondCount_mean_lt_top (p : CriticalOffspring) (b : Bond) (f : Bool) :
    (∫⁻ ω, bondCount b f ω ∂spatialLaw p 5) < ⊤ := by
  let Q : Finset (Site 5) := {(bondEnds b).1,(bondEnds b).2}
  have h (ω : SpatialSample 5) : bondCount b f ω ≤ spineBoxVisits Q ω := by
    apply ENNReal.tsum_le_tsum
    intro n
    unfold bondFlag
    split
    next hc =>
      rcases Sym2.eq_iff.mp (hc.1.trans (bondEnds_mk b).symm) with hc | hc <;>
        rw [Set.indicator_of_mem (by simp [Q,hc.1] : spatialSpine 0 ω n ∈ (Q : Set (Site 5)))] <;> rfl
    next => exact zero_le
  apply (lintegral_mono h).trans_lt
  rw [spineBoxVisits_mean]
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ (green_real (by decide : 3 ≤ 5) 0 x) ▸ ENNReal.ofReal_lt_top

/-- Local test for one physical bond, one direction, and a true mark which is an observed pair. -/
def bondTest (b : Bond) (f : Bool) (t : TestInput) : ℝ≥0∞ :=
  if t.edge ∈ t.observations.pairs ∧ t.edge.1.bond = b ∧ forwardCrosses t.rootSide t.edge f then 1 else 0

/-- Physical directional tests are measurable on the named observation and mark listings. -/
theorem measurable_bondTest (b : Bond) (f : Bool) : measurableTest (bondTest b f) := by
  let e (q : TestCode) := q.2.2.2.2.2
  have he : Measurable e := by unfold e; fun_prop
  have hb : MeasurableSet {q : TestCode | (e q).1.bond = b} := by
    apply (((measurable_snd.comp measurable_terminalStar).comp (measurable_fst.comp he)).prodMk
      (measurable_toward.comp (measurable_fst.comp he))) (Set.to_countable {q : Site 5 × Site 5 | s(q.1,q.2)=b}).measurableSet
  exact Measurable.ite ((measurableSet_listed (by fun_prop : Measurable (fun q : TestCode ↦ q.2.2.2.1)) he).inter
    (hb.inter (measurableSet_crosses (by fun_prop : Measurable (fun q : TestCode ↦ q.2.2.2.2.1)) he f))) measurable_const measurable_const

/-- On a valid named spine mark the directional test reads exactly the underlying lattice step. -/
theorem bondTest_spine (b : Bond) (f : Bool) (ω : SpatialSample 5) (u : Draw ω) (n : ℕ)
    (hi : Function.Injective u.1) (he : namedSpineEdge ω u.1 n ∈ (observed ω u).pairs) :
    bondTest b f (actualMark ω u n) = bondFlag b f (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1)) := by
  let P := namedTerminal (SiteMap ω) u.1 (spineParentTerminal ω.1 n)
  let V := namedTerminal (SiteMap ω) u.1 (spineChildTerminal ω.1 n)
  let a := spatialSpine 0 ω n
  let v := spatialSpine 0 ω (n+1)
  have hp : P.site = a := congrArg Prod.snd (namedSpineStar_parent ω u.1 n)
  have hv : V.site = v := congrArg Prod.snd (namedSpineStar_child ω u.1 n)
  have h := (spineTerminals_truePair ω.1 n).opposite (SiteMap ω)
  have hpb : P.bond = s(a,v) := congrArg₂ Sym2.mk hp (h.2.2.trans hv)
  have hvb : V.bond = s(a,v) := (congrArg₂ Sym2.mk hv (h.2.1.symm.trans hp)).trans Sym2.eq_swap
  have hs := spine_carrier_sides ω u hi n
  have hpA : P.carrier ∈ kestenRootSide ω.1 u.1 n := by
    change (terminalStar P).1 ∈ _
    rw [show terminalStar P = _ from namedSpineStar_parent ω u.1 n]; exact hs.1
  have hvA : V.carrier ∉ kestenRootSide ω.1 u.1 n := by
    change (terminalStar V).1 ∉ _
    rw [show terminalStar V = _ from namedSpineStar_child ω u.1 n]; exact hs.2
  have hedge : namedSpineEdge ω u.1 n = if a=(bondEnds s(a,v)).1 then (P,V) else (V,P) := by
    change (if P.site=(bondEnds P.bond).1 then _ else _) = _
    rw [hp,hpb]
  unfold bondTest
  change (if namedSpineEdge ω u.1 n ∈ (observed ω u).pairs ∧ _ ∧ _ then _ else _) = _
  simp only [he,true_and]
  change (if (namedSpineEdge ω u.1 n).1.bond=b ∧ forwardCrosses (kestenRootSide ω.1 u.1 n)
    (namedSpineEdge ω u.1 n) f then _ else _) = bondFlag b f a v
  rw [hedge]
  by_cases hb : s(a,v)=b
  · subst b
    by_cases hl : a=(bondEnds s(a,v)).1
    · simp only [ite_eq_left hl,bondFlag,decide_eq_true hl]
      cases f <;> simp [hpb,hpA,hvA,forwardCrosses]
    · simp only [ite_eq_right hl,bondFlag,decide_eq_false hl]
      cases f <;> simp [hvb,hpA,hvA,forwardCrosses]
  · by_cases hl : a=(bondEnds s(a,v)).1
    · simp only [ite_eq_left hl,hpb,hb,bondFlag,false_and,ite_false]
    · simp only [ite_eq_right hl,hvb,hb,bondFlag,false_and,ite_false]

/-- At fixed genealogy and spatial labels, averaging the localized test over
names and matching leaves just the observation-event probability times the actual count. -/
theorem kestenValue_bondTest (b : Bond) (f : Bool) (ω : SpatialSample 5) (hf : FiniteFibers ω)
    {S : Set (Observations 5)} (hs : MeasurableSet S) :
    kestenValue (onObservation S (bondTest b f)) ω = bondCount b f ω * observationGivenTree ω S := by
  unfold kestenValue
  rw [dite_eq_left hf]
  change (∫⁻ u : Draw ω, ∑' n, onObservation S (bondTest b f) (actualMark ω u n) ∂drawLaw ω hf) = _
  rw [observationGivenTree,dite_eq_left hf,Measure.map_apply (measurable_observed ω) hs,
    ← lintegral_indicator_const (measurable_observed ω hs)]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (TreeSet ω) (SiteMap ω) hf,namedSpineEdge_crossing_ae ω hf] with u hu hc
  by_cases h : observed ω u ∈ S
  · rw [Set.indicator_of_mem (show u ∈ observed ω ⁻¹' S from h)]
    exact tsum_congr fun n ↦ by
      rw [onObservation,ite_eq_left (show (actualMark ω u n).observations ∈ S from h)]
      exact bondTest_spine b f ω u n hu.1 (hc n).1
  · rw [Set.indicator_of_notMem (show u ∉ observed ω ⁻¹' S from h)]
    simp only [onObservation,show ∀ n, (actualMark ω u n).observations ∉ S from fun _ ↦ h,ite_false,tsum_zero]

/-- On each observation event the integral of a raw tree observable over
the joint seed and shift experiment uses the actual observation kernel. -/
theorem shift_tree_setLIntegral (p : CriticalOffspring) {F : SpatialSample 5 → ℝ≥0∞} (hF : Measurable F)
    {S : Set (Observations 5)} (hS : MeasurableSet S) :
    (∫⁻ t in shiftObservation ⁻¹' S, F t.1.1 ∂shiftExperiment p) =
      ∫⁻ ω, F ω * observationGivenTree ω S ∂spatialLaw p 5 := by
  let base := (spatialLaw p 5) ⊗ₘ seedKernel
  let view (q : SpatialSample 5 × Seed) := codedObservation (sampleCode 0 q)
  have hm : Measurable view := measurable_codedObservation.comp (measurable_sampleCode 0)
  rw [← lintegral_indicator (measurable_shiftObservation hS)]
  change (∫⁻ t, ((view ⁻¹' S).indicator (fun q ↦ F q.1)) t.1 ∂base.prod shiftLaw) = _
  rw [(measurePreserving_fst (μ := base) (ν := shiftLaw)).lintegral_comp
    (show Measurable ((view ⁻¹' S).indicator (fun q ↦ F q.1)) from (hF.comp measurable_fst).indicator (hm hS))]
  rw [show base = _ from rfl,Measure.lintegral_compProd (μ := spatialLaw p 5) (κ := seedKernel)
    (show Measurable ((view ⁻¹' S).indicator (fun q ↦ F q.1)) from (hF.comp measurable_fst).indicator (hm hS))]
  apply lintegral_congr_ae
  filter_upwards [finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5)] with ω hω
  have hw : Measurable (fun s : Seed ↦ codedObservation (sampleCode 0 (ω,s))) := hm.comp measurable_prodMk_left
  rw [← listedObservationGivenTree_eq 0 ω hω,listedObservationGivenTree,Measure.map_apply hw hS,
    ← lintegral_indicator_const (hw hS)]
  rfl

/-- The star cut disintegration gives the actual set integrals of all directional
input counts in the independent common-shift experiment. -/
theorem bondCount_disintegration (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (b : Bond) (f : Bool)
    {S : Set (Observations 5)} (hS : MeasurableSet S) :
    (∫⁻ D in S, conditionalCutMean K (bondTest b f) D ∂observationLaw p) =
      ∫⁻ t in shiftObservation ⁻¹' S, bondCount b f t.1.1 ∂shiftExperiment p := by
  rw [hK.setIntegral _ (measurable_bondTest b f) S hS,shift_tree_setLIntegral p (measurable_bondCount b f) hS]
  exact lintegral_congr_ae ((finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5)).mono
    fun ω hω ↦ kestenValue_bondTest b f ω hω hS)

end BRW.Simplified
