module

public import BRW.MergedTrialLaw
import all BRW.RecurrenceBlocks

@[expose] public section

/-! Realizing a trial of constant probability inside the empty-mark event
on the actual marked sample. The independent uniform name of the entrance
is also a uniform variable independent of its table mark. Only the trial
uses it for thinning. The public observation and its law are unchanged. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Recurrence
open private spine_measurable eval_at from BRW.RecurrenceBlocks

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

/-- Given table mass q, keep a proportion b/q of its empty marks. Only
tables with q ≥ b occur on the spatial event. -/
def threshold (T : Table d) : Name :=
  ⟨min 1 ((successBound p d k / emptyMass p hd T).toReal),
    le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem threshold_mass (T : Table d) (h : successBound p d k ≤ emptyMass p hd T) :
    volume (Set.Iio (threshold p hd k T)) * emptyMass p hd T = successBound p d k := by
  have hq : emptyMass p hd T ≠ 0 := ((successBound_pos p k).trans_le h).ne'
  have hf : emptyMass p hd T ≠ ⊤ := measure_ne_top _ _
  have ht : successBound p d k / emptyMass p hd T ≤ 1 :=
    (ENNReal.div_le_iff hq hf).mpr (by simpa using h)
  have ht' := ENNReal.toReal_mono ENNReal.one_ne_top ht
  rw [ENNReal.toReal_one] at ht'
  rw [unitInterval.volume_Iio]
  dsimp only [threshold]
  rw [min_eq_right ht',ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ht),
    ENNReal.div_mul_cancel hq hf]

def trialAt (w : List ℕ) (Z : MarkedInput d) : Prop :=
  Z.2.1 w < threshold p hd k (readTable hd Z.1 w) ∧ sampleMarks hd Z.1 Z.2.2 w = ∅

def successful (m : ℕ) : Set (MarkedInput d) :=
  {Z | pattern hd k m Z.1 ∧ ∀ r : Bool, trialAt p hd k (spine Z.1.1 (blockLevel m r)) Z}

theorem measurable_trialAt (n : ℕ) :
    MeasurableSet {Z : MarkedInput d | trialAt p hd k (spine Z.1.1 n) Z} := by
  let v := fun Z : MarkedInput d ↦ spine Z.1.1 n
  have hv : Measurable v := (spine_measurable n).comp (measurable_fst.comp measurable_fst)
  have hm : Measurable (fun Z : MarkedInput d ↦ sampleMarks hd Z.1 Z.2.2) :=
    (measurable_sampleMarks hd).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have ht : Measurable (fun Z : MarkedInput d ↦ fun w ↦ readTable hd Z.1 w) :=
    Measurable.of_eval fun w ↦ (measurable_readTable hd w).comp measurable_fst
  have ha := eval_at v _ hv ht
  exact (measurableSet_lt (eval_at v _ hv (measurable_fst.comp measurable_snd))
    ((measurable_of_countable (threshold p hd k)).comp ha)).inter
      (measurableSet_eq_fun (eval_at v _ hv hm) measurable_const)

theorem measurable_successful (m : ℕ) : MeasurableSet (successful p hd k m) := by
  have h := (pattern_probability p hd k {m}).1
  simp only [mem_singleton,forall_eq] at h
  unfold successful
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (measurable_fst h).inter (.iInter fun r ↦ measurable_trialAt p hd k (blockLevel m r))

theorem successful_free {m : ℕ} {Z : MarkedInput d} (h : Z ∈ successful p hd k m) :
    freeRayStep hd Z (3*m+1) := by
  have hx (r : Bool) (q : PortKey) : wordMark hd Z (spine Z.1.1 (blockLevel m r)) q = false := by
    rw [wordMark,pattern_owner hd h.1 r,(h.2 r).2]
    simp
  exact ⟨pattern_external hd h.1,hx false _,hx true _⟩

abbrev Auxiliary (d : ℕ) [NeZero d] :=
  (List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)

def auxLaw : Measure (Auxiliary d) := (nameLaw (List ℕ)).prod (seedLaw p hd)

instance auxProbability : IsProbabilityMeasure (auxLaw p hd) := by
  unfold auxLaw seedLaw
  infer_instance

instance markedProbability : IsProbabilityMeasure (markedInputLaw p hd) := by
  unfold markedInputLaw seedLaw
  infer_instance

/-- Given any finite list of distinct addresses and tables admitting the
common lower bound, the probability that all thinned draws succeed is b^n. -/
theorem conditional_trials {I : Type} [Fintype I] (ω : SpatialSample d) (u : I → List ℕ)
    (hu : Function.Injective u)
    (hm : ∀ i, successBound p d k ≤ emptyMass p hd (readTable hd ω (u i))) :
    auxLaw p hd {B | ∀ i, trialAt p hd k (u i) (ω,B)} = successBound p d k ^ Fintype.card I := by
  let T := fun i ↦ readTable hd ω (u i)
  let key := fun i ↦ (u i,T i)
  have hkey : Function.Injective key := fun _ _ h ↦ hu (congrArg Prod.fst h)
  let V := Set.pi (Set.univ : Set I) fun i ↦ Set.Iio (threshold p hd k (T i))
  let W := Set.pi (Set.univ : Set I) fun _ ↦ ({∅} : Set (Finset ℕ))
  have hV : MeasurableSet V := .pi (Set.to_countable _) fun _ _ ↦ measurableSet_Iio
  have hW : MeasurableSet W := .pi (Set.to_countable _) fun _ _ ↦ measurableSet_singleton _
  let readName := fun (f : List ℕ → Name) i ↦ f (u i)
  let readSeed := fun (f : (List ℕ × Table d) → Finset ℕ) i ↦ f (key i)
  have hv : Measurable readName := Measurable.of_eval fun i ↦ measurable_pi_apply (u i)
  have hw : Measurable readSeed := Measurable.of_eval fun i ↦ measurable_pi_apply (key i)
  have hv' := congrArg (fun μ : Measure (I → Name) ↦ μ V)
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ (volume : Measure Name)) hu)
  have hw' := congrArg (fun μ : Measure (I → Finset ℕ) ↦ μ W)
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun q : List ℕ × Table d ↦ tableMarkMeasure p hd q.2) hkey)
  rw [Measure.map_apply hv hV,Measure.infinitePi_eq_pi (ι := I),Measure.pi_pi] at hv'
  rw [Measure.map_apply hw hW,Measure.infinitePi_eq_pi (ι := I),Measure.pi_pi] at hw'
  have he : {B : Auxiliary d | ∀ i, trialAt p hd k (u i) (ω,B)} =
      (readName ⁻¹' V) ×ˢ (readSeed ⁻¹' W) := by
    ext B
    simp [V,W,readName,readSeed,key,T,trialAt,Set.mem_pi,sampleMarks,forall_and]
  rw [he,auxLaw,seedLaw,Measure.prod_prod,nameLaw,BranchingProcess.fieldMeasure,hv',hw',
    ← prod_mul_distrib]
  exact (prod_congr rfl fun i _ ↦ threshold_mass p hd k (T i) (hm i)).trans (by simp)

end BRW.Merged
