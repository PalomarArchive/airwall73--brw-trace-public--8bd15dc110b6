module

public import BRW.MergedMarkov
import all BRW.MergedMarkov

@[expose] public section

/-! First-step conditioning for hitting one set before leaving another.
The calculation is on the full trajectory measure used in Lemma 2.1. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace BRW.Merged.Markov
open private integrate_step from BRW.MergedMarkov

variable {V : Type*}

def through (U : Set V) (n k : ℕ) : Set (ℕ → V) :=
  {w | ∀ i < k, w (n+i) ∈ U}

def atExit (U A : Set V) (n k : ℕ) : Set (ℕ → V) :=
  through U n k ∩ {w | w (n+k) ∈ A}

def before (U A : Set V) (n : ℕ) : Set (ℕ → V) :=
  ⋃ k, atExit U A n k

theorem mem_before {U A : Set V} {n : ℕ} {w : ℕ → V} :
    w ∈ before U A n ↔ ∃ k, (∀ i < k, w (n+i) ∈ U) ∧ w (n+k) ∈ A :=
  Set.mem_iUnion

theorem exit_disjoint {U A : Set V} (h : Disjoint U A) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (atExit U A n)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun w hi hj ↦ ?_
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact Set.disjoint_left.mp h (hj.1 i h') hi.2
  · exact Set.disjoint_left.mp h (hi.1 j h') hj.2

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
private theorem through_history (U : Set V) (n k : ℕ) :
    ∃ S : Set (↥(Iic (n+k)) → V), through U n k = frestrictLe (n+k) ⁻¹' S :=
  ⟨{a | ∀ (i : ℕ) (hi : i < k), a ⟨n+i,mem_Iic.mpr (by omega)⟩ ∈ U}, rfl⟩

theorem measurable_through (U : Set V) (n k : ℕ) : MeasurableSet (through U n k) := by
  obtain ⟨s,hs⟩ := through_history U n k
  rw [hs]
  exact measurable_frestrictLe _ s.to_countable.measurableSet

theorem measurable_atExit (U A : Set V) (n k : ℕ) : MeasurableSet (atExit U A n k) :=
  (measurable_through U n k).inter (measurable_pi_apply (n+k) A.to_countable.measurableSet)

theorem measurable_before (U A : Set V) (n : ℕ) : MeasurableSet (before U A n) :=
  MeasurableSet.iUnion (measurable_atExit U A n)

variable (P : Kernel V V) [IsMarkovKernel P] (x : V)

def continueStep (U : Set V) (f : V → ℝ≥0∞) (z : V) :=
  U.indicator (fun a ↦ ∫⁻ y, f y ∂P a) z

private theorem through_succ (U : Set V) (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in through U n (k+1), f (w (n+(k+1))) ∂law P x) =
      ∫⁻ w in through U n k, continueStep P U f (w (n+k)) ∂law P x := by
  obtain ⟨s,hs⟩ := through_history U n k
  let t := s ∩ {a | a ⟨n+k,mem_Iic.mpr le_rfl⟩ ∈ U}
  have h (w : ℕ → V) : frestrictLe (n+k) w ∈ t ↔ w ∈ through U n k ∧ w (n+k) ∈ U := by
    rw [hs]; rfl
  have h' (w : ℕ → V) : w ∈ through U n (k+1) ↔ w ∈ through U n k ∧ w (n+k) ∈ U := by
    constructor
    · exact fun hw ↦ ⟨fun i hi ↦ hw i (by omega),hw k (by omega)⟩
    · rintro ⟨hw,hu⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact hw i hi
      · exact hu
  rw [← lintegral_indicator (measurable_through ..),← lintegral_indicator (measurable_through ..)]
  convert integrate_step P x (n+k) (t.indicator (fun _ ↦ 1)) f using 1
  · apply lintegral_congr
    intro w
    simp [Set.indicator_apply,h,h',← Nat.add_assoc]
  · apply lintegral_congr
    intro w
    by_cases hw : w ∈ through U n k <;> by_cases hu : w (n+k) ∈ U <;>
      simp [Set.indicator_apply,h,hw,hu,continueStep]

private theorem through_integral (U : Set V) (n k : ℕ) (f : V → ℝ≥0∞) :
    (∫⁻ w in through U n k, f (w (n+k)) ∂law P x) =
      ∫⁻ w, ((continueStep P U)^[k] f) (w n) ∂law P x := by
  induction k generalizing f with
  | zero =>
    have he : through U n 0 = Set.univ := by ext; simp [through]
    simp [he]
  | succ k ih => rw [through_succ,ih,Function.iterate_succ_apply]

private theorem atExit_prob (U A : Set V) (n k : ℕ) :
    law P x (atExit U A n k) =
      ∫⁻ w, ((continueStep P U)^[k] (A.indicator 1)) (w n) ∂law P x := by
  rw [← through_integral]
  have hm : MeasurableSet {w : ℕ → V | w (n+k) ∈ A} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ V) (n+k) A.to_countable.measurableSet
  have he (w : ℕ → V) : A.indicator (1 : V → ℝ≥0∞) (w (n+k)) =
      {w : ℕ → V | w (n+k) ∈ A}.indicator 1 w := by simp [Set.indicator_apply]
  simp_rw [he]
  rw [lintegral_indicator_one hm,Measure.restrict_apply hm,Set.inter_comm]
  rfl

private theorem zero_integral (f : V → ℝ≥0∞) :
    (∫⁻ w, f (w 0) ∂law P x) = f x := by
  rw [← lintegral_map (measurable_of_countable f) (measurable_pi_apply _),
    start_map,lintegral_dirac]

private theorem atExit_zero (U A : Set V) (k : ℕ) :
    law P x (atExit U A 0 k) = ((continueStep P U)^[k] (A.indicator 1)) x := by
  rw [atExit_prob,zero_integral]

private theorem atExit_one (U A : Set V) (k : ℕ) :
    law P x (atExit U A 1 k) = ∫⁻ y, law P y (atExit U A 0 k) ∂P x := by
  rw [atExit_prob]
  simp_rw [atExit_zero]
  let f := (continueStep P U)^[k] (A.indicator 1)
  have h := integrate_step P x 0 (fun _ ↦ 1) f
  simp only [one_mul,Nat.zero_add] at h
  exact h.trans (zero_integral P x (fun z ↦ ∫⁻ y, f y ∂P z))

theorem first_step {U A : Set V} (h : Disjoint U A) :
    law P x (before U A 1) = ∫⁻ y, law P y (before U A 0) ∂P x := by
  have hm (y n) : law P y (before U A n) = ∑' k, law P y (atExit U A n k) :=
    measure_iUnion (exit_disjoint h n) (measurable_atExit U A n)
  simp_rw [hm,atExit_one]
  rw [lintegral_tsum (fun _ ↦ (measurable_of_countable _).aemeasurable)]

theorem before_zero {U A : Set V} (h : x ∈ U) (ha : x ∉ A) :
    law P x (before U A 0) = law P x (before U A 1) := by
  apply measure_congr
  filter_upwards [(mem_ae_iff_prob_eq_one (measurable_pi_apply (X := fun _ : ℕ ↦ V)
    0 (measurableSet_singleton x))).mpr (start P x)] with w hw
  change w 0 = x at hw
  apply propext
  change w ∈ before U A 0 ↔ w ∈ before U A 1
  simp only [mem_before,Nat.zero_add]
  constructor
  · rintro ⟨_|k,hk,hk'⟩
    · exact (ha (hw ▸ hk')).elim
    · exact ⟨k,fun i hi ↦ by rw [Nat.add_comm]; exact hk (i+1) (by omega),
        by rw [Nat.add_comm]; exact hk'⟩
  · rintro ⟨k,hk,hk'⟩
    refine ⟨k+1,?_,by rw [Nat.add_comm]; exact hk'⟩
    rintro (_|i) hi
    · rw [hw]; exact h
    · rw [Nat.add_comm]
      exact hk i (by omega)

theorem before_out {U A : Set V} (h : x ∉ U) :
    law P x (before U A 0) = if x ∈ A then 1 else 0 := by
  by_cases ha : x ∈ A
  · rw [ite_eq_left ha]
    exact le_antisymm prob_le_one ((start P x).symm.le.trans
      (measure_mono fun w hw ↦ mem_before.mpr ⟨0,by simp,by change w 0 = x at hw; simpa [hw] using ha⟩))
  · rw [ite_eq_right ha]
    refine measure_mono_null (t := {w | w 0 = x}ᶜ) ?_ ?_
    · intro w hw he
      change w 0 = x at he
      obtain ⟨_|k,hk,hk'⟩ := mem_before.mp hw
      · exact ha (he ▸ hk')
      · exact h (he ▸ hk 0 (by omega))
    · have hm : MeasurableSet {w : ℕ → V | w 0 = x} :=
        measurable_pi_apply (X := fun _ : ℕ ↦ V) 0 (measurableSet_singleton x)
      rw [prob_compl_eq_one_sub hm,start,tsub_self]

end BRW.Merged.Markov
