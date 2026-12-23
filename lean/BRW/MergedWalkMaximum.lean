module

public import BRW.MergedWalkExcessive
import all BRW.MergedFirstStep

@[expose] public section

/-! Maximal inequality for a positive excessive function. The clipped
functions below will vanish eventually along almost every trajectory. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
open BRW.Merged.Markov (continueStep)
open private atExit_zero from BRW.MergedFirstStep

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  {P : Kernel V V} [IsMarkovKernel P] {o : V} {g : V → ℝ≥0∞}

theorem hit_le {u : V → ℝ≥0∞} (hh : ∀ x, (∫⁻ y, u y ∂P x) ≤ u x)
    (A : Set V) (ha : ∀ y ∈ A, 1 ≤ u y) (x : V) :
    law P x (before Aᶜ A 0) ≤ u x := by
  rw [before,measure_iUnion (exit_disjoint disjoint_compl_left 0)
    (measurable_atExit Aᶜ A 0),ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  simp_rw [atExit_zero]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq]
    by_cases hx : x ∈ A
    · simpa [continueStep,hx] using ha x hx
    · simp only [continueStep,Set.indicator_of_mem (Set.mem_compl hx),
        Set.indicator_of_notMem hx,add_zero]
      rw [← lintegral_finsetSum _ (fun _ _ ↦ measurable_of_countable _)]
      exact (lintegral_mono ih).trans (hh x)

theorem Fades.eventually_small (h : Fades P o g) (a : ℝ≥0∞) (ha : a ≠ ∞) :
    ∀ᵐ w ∂law P o, ∀ᶠ n in atTop, a * g (w n) < 1 := by
  let A := {y | 1 ≤ a * g y}
  have he (n : ℕ) : law P o (before Aᶜ A n) ≤ a * ∫⁻ w, g (w n) ∂law P o := by
    have hmul (x) : (∫⁻ y, a * g y ∂P x) ≤ a * g x := by
      rw [lintegral_const_mul _ (measurable_of_countable g)]
      exact mul_le_mul_right (h.excess _) _
    have hm : Measurable (fun w : ℕ → V ↦ g (w n)) :=
      (measurable_of_countable g).comp (measurable_pi_apply _)
    rw [← restart P o disjoint_compl_left,← lintegral_const_mul _ hm]
    exact lintegral_mono fun w ↦ hit_le hmul A (fun _ hh ↦ hh) _
  have hd : Tendsto (fun n ↦ a * ∫⁻ w, g (w n) ∂law P o) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul ha).tendsto 0).comp h.decay
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto' hd fun n ↦ le_trans (measure_mono ?_) (he n)
  intro w hw
  have hh : ¬ ∀ᶠ i in atTop, a * g (w i) < 1 := hw
  rw [eventually_atTop] at hh
  push Not at hh
  obtain ⟨m,hm,he⟩ := hh n
  have hm' : ∃ k, w (n+k) ∈ A := ⟨m-n,by rwa [Nat.add_sub_of_le hm]⟩
  exact mem_before.mpr ⟨Nat.find hm',fun i hi ↦ Nat.find_min hm' hi,Nat.find_spec hm'⟩

end BRW.Merged.WalkTrace
