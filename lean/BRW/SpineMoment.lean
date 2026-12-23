module

public import BRW.Tree
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

/-! The mean number of ordinary children of a spine particle, used in Lemma 2.1. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BRW

private theorem extraChildren_identity (k : ℕ) :
    (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) + 1 =
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2) + k := by
  cases k with
  | zero => norm_num
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    ring

/-- Size bias changes the mean number of noncontinuing children to the variance. -/
theorem CriticalOffspring.tsum_extraChildren (p : CriticalOffspring) :
    ∑' k : ℕ, (k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞) * p.μ k = p.variance := by
  apply (ENNReal.add_left_inj ENNReal.one_ne_top).mp
  conv_lhs => rhs; rw [← p.μ.tsum_coe]
  rw [← ENNReal.tsum_add]
  conv_rhs => rw [← p.critical, CriticalOffspring.variance, centeredSecondMoment, ← ENNReal.tsum_add]
  apply tsum_congr
  intro k
  simpa [add_mul] using congrArg (· * p.μ k) (extraChildren_identity k)

/-- Expected number of off-spine children under the joint family-size and mark law. -/
theorem CriticalOffspring.mean_extraChildren (p : CriticalOffspring) :
    (∫⁻ m : MarkedFamily, ((m.1 - 1 : ℕ) : ℝ≥0∞) ∂p.markedLaw.toMeasure) = p.variance := by
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change (∑' m : (k : ℕ) × Fin k, ((m.1 - 1 : ℕ) : ℝ≥0∞) * p.μ m.1) = _
  rw [ENNReal.tsum_sigma']
  simpa [tsum_fintype, nsmul_eq_mul, mul_assoc] using p.tsum_extraChildren

/-- Under the Kesten law the marked family at each spine level has the marked law. -/
theorem CriticalOffspring.markedFamily_at (p : CriticalOffspring) (n : ℕ) :
    MeasurePreserving (fun ω : KestenSample ↦ ω.1 n) (kestenLaw p) p.markedLaw.toMeasure := by
  have hm : MeasurePreserving (BranchingProcess.coord (α := MarkedFamily) n)
      (BranchingProcess.fieldMeasure p.markedLaw.toMeasure) p.markedLaw.toMeasure :=
    ⟨BranchingProcess.measurable_coord _, BranchingProcess.map_coord _ _⟩
  exact hm.comp (measurePreserving_fst (μ := _) (ν := ordinaryLaw p))

theorem CriticalOffspring.mean_extraChildren_at (p : CriticalOffspring) (n : ℕ) :
    (∫⁻ ω : KestenSample, (((ω.1 n).1 - 1 : ℕ) : ℝ≥0∞) ∂kestenLaw p) = p.variance :=
  ((p.markedFamily_at n).lintegral_comp
    (measurable_of_countable (f := fun m : MarkedFamily ↦ ((m.1 - 1 : ℕ) : ℝ≥0∞)))).trans
    p.mean_extraChildren

end BRW
