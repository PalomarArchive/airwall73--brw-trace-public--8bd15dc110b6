module

public import BRW.MergedWalkPotential
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! No irreducibility is needed when every state is visited finitely
often. Use a strictly positive summable mixture of hitting probabilities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (P : Kernel V V) [IsMarkovKernel P] (o : V)

theorem exists_fades (ht : ∀ y, law P o (returnsInfinitelyOften y) = 0) :
    ∃ g, Fades P o g := by
  obtain ⟨u,hu,hs⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero V
  let g (x : V) := ∑' y, u y * hit P y x
  have le (x y : V) : u y * hit P y x ≤ u y :=
    mul_le_of_le_one_right zero_le prob_le_one
  have hf (y) : u y ≠ ⊤ :=
    ((ENNReal.le_tsum (f := u) y).trans_lt (hs.trans ENNReal.one_lt_top)).ne
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun y ↦ u y * hit P y x) x)
    simpa only [hit_origin,mul_one] using hu x
  · intro x
    exact (ENNReal.tsum_le_tsum (le x)).trans hs.le
  · intro x
    unfold g
    rw [lintegral_tsum (fun _ ↦ (measurable_of_countable _).aemeasurable)]
    refine ENNReal.tsum_le_tsum fun y ↦ ?_
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    exact mul_le_mul_right (hit_average P y x) _
  · let a (n : ℕ) (y : V) := u y * law P o (before {y}ᶜ {y} n)
    have h (n : ℕ) : (∫⁻ w, g (w n) ∂law P o) = ∫⁻ y, a n y ∂Measure.count := by
      have hm y : Measurable (fun w : ℕ → V ↦ hit P y (w n)) :=
        (measurable_of_countable (hit P y)).comp (measurable_pi_apply n)
      have hm' y : Measurable (fun w : ℕ → V ↦ u y * hit P y (w n)) :=
        measurable_const.mul (hm y)
      unfold g
      rw [lintegral_tsum (fun y ↦ (hm' y).aemeasurable),
        lintegral_count]
      refine tsum_congr fun y ↦ ?_
      rw [lintegral_const_mul _ (hm y)]
      exact congrArg (u y * ·) (restart P o disjoint_compl_left n)
    simp_rw [h]
    have ht' (y) : Tendsto (fun n ↦ a n y) atTop (𝓝 0) := by
      have hz := hit_mean_limit P o y (ht y)
      simp_rw [hit,restart P o disjoint_compl_left] at hz
      simpa [a,Function.comp_def] using
        ((ENNReal.continuous_const_mul (hf y)).tendsto 0).comp hz
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (F := a)
      (f := fun _ ↦ 0) u (fun _ ↦ measurable_of_countable _)
      (fun n ↦ Eventually.of_forall fun y ↦ mul_le_of_le_one_right zero_le prob_le_one)
      (by rw [lintegral_count]; exact (hs.trans ENNReal.one_lt_top).ne)
      (Eventually.of_forall ht')
    simpa using hlim

end BRW.Merged.WalkTrace
