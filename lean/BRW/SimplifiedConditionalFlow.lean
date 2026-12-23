module

public import BRW.SimplifiedSpineFlow
public import BRW.ProofCutIntensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.Floor
import all BRW.ProofCutIntensity
import all BRW.ProofCuttingIdentity
import all BRW.OrdinaryPoint
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! The conditional current of the displaced spine. We use the existing
sampling kernel for names and matchings and add one independent spatial vector. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five Cut
open BRW.Cut (Seed seedKernel sampleCode codedObservation levelLaw observedCode restrictNames
  terminalRecord)
open private measurable_sampleCode measurable_codedObservation levelLaw_fst measurable_observedCode
  terminalRecord_eq from BRW.ProofCutIntensity
open BRW.Cut (Forest.toSlots)
open private Forest.listed_toSlots from BRW.ProofCuttingIdentity
open BRW.Five (observedBond)
open private observedBond_iff measurableSet_observedBond_code measurable_spatialSpine
  from BRW.ProofTelescopeEstimate
open private green_real from BRW.OrdinaryPoint

/-- Joint sample of the spatial tree, its terminal names and matching, and the shared shift. -/
abbrev ShiftSample := (SpatialSample 5 × Seed) × (Fin 5 → ℝ)

/-- The shift is drawn independently after the actual conditional star randomization. -/
def shiftExperiment (p : CriticalOffspring) : Measure ShiftSample :=
  ((spatialLaw p 5) ⊗ₘ seedKernel).prod shiftLaw

/-- The joint shift experiment has probability one. -/
instance shiftExperiment_probability (p : CriticalOffspring) : IsProbabilityMeasure (shiftExperiment p) := by
  unfold shiftExperiment
  infer_instance

/-- Marginalizing the completion seed and shift recovers the Kesten law. -/
theorem shiftExperiment_tree (p : CriticalOffspring) :
    MeasurePreserving (fun t : ShiftSample ↦ t.1.1) (shiftExperiment p) (spatialLaw p 5) := by
  have h : MeasurePreserving Prod.fst ((spatialLaw p 5) ⊗ₘ seedKernel) (spatialLaw p 5) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact h.comp measurePreserving_fst

/-- Network observed by the test. It contains the terminal lists, names and
completed matching and omits the genealogy and the displacement vector. -/
def shiftObservation (s : ShiftSample) : Observations 5 := codedObservation (sampleCode 0 s.1)

/-- The observed network is a measurable function of the joint sample. -/
theorem measurable_shiftObservation : Measurable shiftObservation :=
  (measurable_codedObservation.comp (measurable_sampleCode 0)).comp measurable_fst

/-- The observation marginal is exactly the star-network observation law. -/
theorem shiftExperiment_observation (p : CriticalOffspring) :
    MeasurePreserving shiftObservation (shiftExperiment p) (observationLaw p) := by
  have h : MeasurePreserving (fun s ↦ codedObservation (sampleCode 0 s))
      ((spatialLaw p 5) ⊗ₘ seedKernel) (observationLaw p) := by
    refine ⟨measurable_codedObservation.comp (measurable_sampleCode 0), ?_⟩
    have he := levelLaw_fst p 0
    unfold levelLaw Measure.fst at he
    rw [Measure.map_map measurable_fst (measurable_observedCode 0)] at he
    exact he
  exact h.comp measurePreserving_fst

/-- The terminal list can be read using the same names and an empty auxiliary
matching; the terminal list is independent of the completion. -/
theorem shiftObservation_terminals (t : ShiftSample) :
    (shiftObservation t).terminals =
      (observed t.1.1 (restrictNames t.1.1 t.1.2.1, fun _ ↦ ∅)).terminals := by
  ext a
  change (∃ k, Forest.toSlots _ _ k = .inr a) ↔ ∃ q : Terminal (TreeSet t.1.1), _
  rw [Forest.listed_toSlots]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩, (terminalRecord_eq _ _ ⟨q,hq⟩).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,q.property,(terminalRecord_eq _ _ q).symm⟩

/-- Bonds visible in the observation are precisely the actual simple-trace bonds. -/
theorem shiftObservation_bond (t : ShiftSample) (x y : Site 5) :
    observedBond (shiftObservation t) x y ↔ presentBond 0 t.1.1 x y := by
  simpa only [observedBond, presentBond, shiftObservation_terminals] using
    (observedBond_iff t.1.1 (restrictNames t.1.1 t.1.2.1, fun _ ↦ ∅) x y)

/-- Heights computed from missing bonds are measurable in the star observation. -/
theorem measurable_shiftHeight (x : Site 5) : Measurable (fun D ↦ shiftHeight D x) := by
  have hb (a b : Site 5) : MeasurableSet {D : Observations 5 | observedBond D a b} :=
    measurableSet_observedBond_code a b
  have hm (a : Site 5) : MeasurableSet {D | a ∈ missingEndpoints D} := by
    change MeasurableSet {D : Observations 5 | ∃ b, (lattice 5).Adj a b ∧ ¬observedBond D a b}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b ↦ (MeasurableSet.const _).inter (hb a b).compl
  have hlt (k : ℕ) : MeasurableSet {D | shiftHeight D x < k} := by
    have he : {D | shiftHeight D x < k} =
        {D : Observations 5 | heightCap x < k} ∪ ⋃ a : Site 5,
          {D | a ∈ missingEndpoints D} ∩ {D | ⌊dist x a⌋₊ < k} := by
      ext D
      constructor
      · intro h
        obtain hc | ⟨a,ha,he⟩ := Nat.sInf_mem (Set.insert_nonempty (heightCap x)
          ((fun a ↦ ⌊dist x a⌋₊) '' missingEndpoints D))
        · exact Or.inl (hc ▸ h)
        · have he' : ⌊dist x a⌋₊ = shiftHeight D x := he
          exact Or.inr (Set.mem_iUnion.mpr ⟨a,ha,he'.le.trans_lt h⟩)
      · rintro (h | h)
        · exact (Nat.sInf_le (Set.mem_insert _ _)).trans_lt h
        · obtain ⟨a,ha,hh⟩ := Set.mem_iUnion.mp h
          exact (Nat.sInf_le (s := insert (heightCap x) ((fun a ↦ ⌊dist x a⌋₊) '' missingEndpoints D))
            (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)).trans_lt hh
    rw [he]
    exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun a ↦ (hm a).inter (MeasurableSet.const _))
  apply measurable_to_countable'
  intro k
  have he : (fun D ↦ shiftHeight D x) ⁻¹' {k} = {D | shiftHeight D x < k+1} \ {D | shiftHeight D x < k} := by
    ext D; change shiftHeight D x = k ↔ shiftHeight D x < k+1 ∧ ¬ shiftHeight D x < k; omega
  rw [he]
  exact (hlt _).diff (hlt _)

/-- The coordinatewise shifted position is measurable in all sampled data,
including a sample-dependent site. -/
theorem measurable_shifted_at {a : ShiftSample → Site 5} (ha : Measurable a) :
    Measurable (fun t ↦ shiftedSite (shiftObservation t) t.2 (a t)) := by
  have hp : Measurable (fun q : Site 5 × ShiftSample ↦ shiftHeight (shiftObservation q.2) q.1) :=
    measurable_from_prod_countable_right fun x ↦ (measurable_shiftHeight x).comp measurable_shiftObservation
  have hh := hp.comp (ha.prodMk measurable_id)
  apply measurable_pi_iff.mpr
  intro i
  have hreal := (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp hh
  exact ((measurable_pi_apply i).comp ha).add ((hreal.mul ((measurable_pi_apply i).comp measurable_snd)).div_const 4 |>.floor)

/-- Signed count on one output bond of the sampled displaced ray, before conditioning. -/
def sampledCrossings (t : ShiftSample) (x : Site 5) (i : Fin 5) :=
  displacedSpineFlow t.1.1 (shiftObservation t) t.2 x i

/-- The pathwise crossing count on a fixed bond is measurable. -/
theorem measurable_sampledCrossings (x : Site 5) (i : Fin 5) : Measurable (fun t ↦ sampledCrossings t x i) := by
  apply Measurable.tsum
  intro n
  let Y (n : ℕ) (t : ShiftSample) := spatialSpine 0 t.1.1 n
  have hY (j : ℕ) : Measurable (Y j) := (measurable_spatialSpine j).comp (measurable_fst.comp measurable_fst)
  have hr (a b : ℕ) := (measurable_of_countable (fun q : Site 5 × Site 5 ↦ routedCrossing q.1 q.2 x i)).comp
    ((measurable_shifted_at (hY a)).prodMk (measurable_shifted_at (hY b)))
  have hc : MeasurableSet ((fun t : ShiftSample ↦ (Y n t,Y (n+1) t)) ⁻¹'
      {q : Site 5 × Site 5 | q.1 = (bondEnds s(q.1,q.2)).1}) := ((hY n).prodMk (hY (n+1))) (Set.to_countable _).measurableSet
  exact Measurable.ite hc (hr n (n+1)) (hr (n+1) n).neg

/-- The original spine Green mass in the deterministic cube gives integrability
of every output crossing under the full joint law. -/
theorem integrable_sampledCrossings (p : CriticalOffspring) (x : Site 5) (i : Fin 5) :
    Integrable (fun t ↦ sampledCrossings t x i) (shiftExperiment p) := by
  let Q := latticeCube (0 : Site 5) (2*(1+dist 0 x)+1)
  refine ⟨(measurable_sampledCrossings x i).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hz : ∀ᵐ t ∂shiftExperiment p, ∀ j, t.2 j ∈ Set.Ico 0 1 :=
    Measure.quasiMeasurePreserving_snd.ae shiftLaw_mem_cube
  refine (lintegral_mono_ae (hz.mono (fun t ht ↦ enorm_displacedSpineFlow_le t.1.1 (shiftObservation t) ht x i))).trans_lt ?_
  change (∫⁻ t, spineBoxVisits Q t.1.1 ∂shiftExperiment p) < ⊤
  rw [(shiftExperiment_tree p).lintegral_comp (measurable_spineBoxVisits Q), spineBoxVisits_mean]
  exact ENNReal.sum_lt_top.mpr fun z _ ↦ (green_real (by decide : 3 ≤ 5) 0 z) ▸ ENNReal.ofReal_lt_top

/-- The sigma algebra of the named star network used for the conditional current. -/
abbrev shiftObservationSpace := MeasurableSpace.comap shiftObservation inferInstance

/-- The conditional mean of the displaced spine, averaging over both the
hidden spine data and the common uniform vector given the named network. -/
def conditionalSpineFlow (p : CriticalOffspring) (t : ShiftSample) (x : Site 5) (i : Fin 5) : ℝ :=
  (shiftExperiment p)[fun s ↦ sampledCrossings s x i | shiftObservationSpace] t

/-- Conditioning preserves the unit divergence of the displaced spine
simultaneously at all lattice vertices. -/
theorem conditionalSpineFlow_unit (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    ∀ x, latticeDivergence (conditionalSpineFlow p t) x = if x = 0 then 1 else 0 := by
  let μ := shiftExperiment p
  have hm : shiftObservationSpace ≤ (inferInstance : MeasurableSpace ShiftSample) := measurable_shiftObservation.comap_le
  have hz : ∀ᵐ t ∂μ, ∀ j, t.2 j ∈ Set.Ico 0 1 := Measure.quasiMeasurePreserving_snd.ae shiftLaw_mem_cube
  have htree := (shiftExperiment_tree p).quasiMeasurePreserving.ae (displacedSpineFlow_unit p)
  apply ae_all_iff.mpr
  intro x
  let c : ℝ := if x=0 then 1 else 0
  let f (i : Fin 5) (t : ShiftSample) := sampledCrossings t x i
  let g (i : Fin 5) (t : ShiftSample) := sampledCrossings t (x-unit i) i
  have hf (i) : Integrable (f i) μ := integrable_sampledCrossings p x i
  have hg (i) : Integrable (g i) μ := integrable_sampledCrossings p (x-unit i) i
  have hpath : (∑ i, (f i - g i)) =ᵐ[μ] (fun _ ↦ c) := by
    filter_upwards [hz,htree] with t ht h
    simpa only [Finset.sum_apply, Pi.sub_apply, latticeDivergence, f, g, c, sampledCrossings]
      using h (shiftObservation t) t.2 ht x
  have he := condExp_congr_ae (m := shiftObservationSpace) hpath
  rw [condExp_const hm c] at he
  have hsum := condExp_finsetSum (s := (univ : Finset (Fin 5))) (fun i _ ↦ (hf i).sub (hg i)) shiftObservationSpace
  have hcoords := ae_all_iff.mpr (fun i ↦ condExp_sub (hf i) (hg i) shiftObservationSpace)
  filter_upwards [he, hsum, hcoords] with t hc hsum' hdiff
  calc
    _ = ∑ i, μ[f i - g i | shiftObservationSpace] t := sum_congr rfl fun i _ ↦ (hdiff i).symm
    _ = _ := by simpa only [Finset.sum_apply] using hsum'.symm.trans hc

/-- All simple-trace missing bonds carry zero conditional current. The event
that a particular bond is missing is known to the observation. -/
theorem conditionalSpineFlow_zero_of_missing (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    ∀ x i, ¬presentBond 0 t.1.1 x (x+unit i) → conditionalSpineFlow p t x i = 0 := by
  let μ := shiftExperiment p
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro i
  let A := {t : ShiftSample | ¬observedBond (shiftObservation t) x (x+unit i)}
  have hA : MeasurableSet[shiftObservationSpace] A :=
    ⟨{D | ¬observedBond D x (x+unit i)}, (measurableSet_observedBond_code x (x+unit i)).compl, rfl⟩
  let f := fun t ↦ sampledCrossings t x i
  have hz : ∀ᵐ t ∂μ, ∀ j, t.2 j ∈ Set.Ico 0 1 := Measure.quasiMeasurePreserving_snd.ae shiftLaw_mem_cube
  have hzero : A.indicator f =ᵐ[μ] (0 : ShiftSample → ℝ) := by
    filter_upwards [hz] with t ht
    by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h]
      let u : Draw t.1.1 := (restrictNames t.1.1 t.1.2.1, fun _ ↦ ∅)
      have hx := (shiftObservation_bond t x (x+unit i)).not.mp h
      have hh (v) : shiftHeight (shiftObservation t) v = shiftHeight (observed t.1.1 u) v := by
        simp only [shiftHeight, missingEndpoints, observedBond, shiftObservation_terminals, u]
      have hsite : shiftedSite (shiftObservation t) t.2 = shiftedSite (observed t.1.1 u) t.2 := by
        funext v j
        simp only [shiftedSite, hh]
      simpa only [f, sampledCrossings, displacedSpineFlow, displacedStep, hsite, Pi.zero_apply] using
        displacedSpineFlow_zero_of_missing t.1.1 u ht hx
    · simp only [Set.indicator_of_notMem h, Pi.zero_apply]
  have hc := (condExp_indicator (integrable_sampledCrossings p x i) hA).symm.trans (condExp_congr_ae hzero)
  rw [condExp_zero] at hc
  filter_upwards [hc] with t h hm
  rw [Set.indicator_of_mem ((shiftObservation_bond t x (x+unit i)).not.mpr hm : t ∈ A)] at h
  exact h

end BRW.Simplified
