module

public import BRW.MergedUniformField
public import BRW.MergedSeries
import all BRW.RecurrenceBlocks

@[expose] public section

/-! Use the independent uniforms below the common threshold. This
proves the exact trials of §8.3 on the space sampling the marks. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Merged.Uniform
open Simplified Simplified.Dimer Recurrence
open BRW.Recurrence (every)
open private spine_measurable eval_at read_field measurable_every field_every from BRW.RecurrenceBlocks

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

def event (m : ℕ) : Set (Input d) :=
  {X | pattern hd k m X.1 ∧
    ∀ r : Bool, uniforms hd X (spine X.1.1 (blockLevel m r)) < successLevel p hd k}

theorem event_free {m : ℕ} {X : Input d} (h : X ∈ event p hd k m) :
    freeRayStep hd (output p hd X) (3*m+1) := by
  have he (r : Bool) (q : PortKey) :
      wordMark hd (output p hd X) (spine X.1.1 (blockLevel m r)) q = false := by
    have hem := empty p hd X _ k (pattern_mass_lower hd p h.1 r) (h.2 r)
    simp [wordMark,output,pattern_owner hd h.1 r,show
      sampleMarks hd X.1 (seeds p hd X.2.2) _ = ∅ from hem]
  exact ⟨pattern_external hd h.1,he false _,he true _⟩

theorem finite_trials (F : Finset ℕ) :
    MeasurableSet (⋂ m ∈ F, event p hd k m) ∧
    inputLaw p d (⋂ m ∈ F, event p hd k m) = (trialMass p d k)^F.card := by
  let addr (ω : SpatialSample d) (q : F × Bool) := spine ω.1 (blockLevel q.1.val q.2)
  let test (ω : SpatialSample d) (U : List ℕ → Name) (q : F × Bool) := U (addr ω q)
  have hm : Measurable (Function.uncurry test) :=
    Measurable.of_eval fun q ↦ eval_at _ _
      ((spine_measurable _).comp (measurable_fst.comp measurable_fst)) measurable_snd
  have htest (ω) : MeasurePreserving (test ω) (nameLaw (List ℕ)) (nameLaw (F × Bool)) :=
    read_field _ _ (trial_words_injective F ω.1)
  have h := (MeasurePreserving.id (spatialLaw p d)).skew_product hm
    (ae_of_all _ fun ω ↦ (htest ω).map_eq)
  have hproj : MeasurePreserving (fun X : Input d ↦ (X.1,uniforms hd X)) (inputLaw p d)
      ((spatialLaw p d).prod (nameLaw (List ℕ))) :=
    ((MeasurePreserving.id _).prod measurePreserving_snd).comp (joint p hd)
  let A := {ω | ∀ m ∈ F, pattern hd k m ω}
  let B := A ×ˢ every (F × Bool) (Set.Iio (successLevel p hd k))
  have hb : MeasurableSet B :=
    (pattern_probability p hd k F).1.prod (measurable_every _ measurableSet_Iio)
  have he : (⋂ m ∈ F, event p hd k m) =
      (fun X : Input d ↦ (X.1,test X.1 (uniforms hd X))) ⁻¹' B := by
    ext X
    simp only [Set.mem_iInter,event,Set.mem_ofPred_eq,Set.mem_preimage,B,Set.mem_prod,A,
      every,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Iio]
    exact ⟨fun hh ↦ ⟨fun m hm ↦ (hh m hm).1,fun q ↦ (hh q.1.val q.1.property).2 q.2⟩,
      fun ⟨h₁,h₂⟩ m hm ↦ ⟨h₁ m hm,fun r ↦ h₂ (⟨m,hm⟩,r)⟩⟩
  rw [he]
  refine ⟨(h.comp hproj).measurable hb,((h.comp hproj).measure_preimage hb.nullMeasurableSet).trans ?_⟩
  simp only [B,A,Measure.prod_prod,(pattern_probability p hd k F).2,nameLaw,field_every,
    unitInterval.volume_Iio,level_mass,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    trialMass,mul_pow,← pow_mul,Nat.mul_comm F.card]

theorem measurable_event (m : ℕ) : MeasurableSet (event p hd k m) := by
  simpa using (finite_trials p hd k {m}).1

theorem probability (m : ℕ) : inputLaw p d (event p hd k m) = trialMass p d k := by
  simpa using (finite_trials p hd k {m}).2

theorem independent : iIndepSet (event p hd k) (inputLaw p d) := by
  apply (iIndepSet_iff_meas_biInter (measurable_event p hd k)).mpr
  intro F
  simp [(finite_trials p hd k F).2,probability]

theorem trials (hk : 2 ≤ k) (hp : 0 < p.μ k) :
    SuccessfulBlocks (inputLaw p d) (event p hd k) := by
  have hm := measurable_event p hd k
  have hi := independent p hd k
  refine ⟨hm,fun _ _ hij ↦ (hi.iIndepFun_indicator (β := ℝ)).indepFun hij,?_,?_⟩
  · intro i
    have h := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := inputLaw p d)
      (hm i).nullMeasurableSet
    have h₀ := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := inputLaw p d)
      (hm 0).nullMeasurableSet
    refine ⟨h.aemeasurable,h₀.aemeasurable,?_⟩
    simp only [h.map_eq,h₀.map_eq,Measure.real,probability]
  · rw [probability,trialMass,patternMass]
    have hk' : 0 < (k : ℝ≥0∞) := by exact_mod_cast (show 0 < k by omega)
    have hstep : 0 < (((2*d : ℕ) : ℝ≥0∞)⁻¹) := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (ENNReal.mul_pos_iff.mpr ⟨hk',hp⟩) _,ENNReal.pow_pos hstep _⟩,
      ENNReal.pow_pos (successBound_pos p k) _⟩

end BRW.Merged.Uniform
