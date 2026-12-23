module

public import BRW.MergedMixture

@[expose] public section

/-! Dec23 line 1116, at any specified spine vertex. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BRW.Merged.Mixture

theorem infinite_second :
    (∑' k : ℕ, (k : ℝ≥0∞) * ((k-1 : ℕ) : ℝ≥0∞)^2 * offspring k) = ∞ := by
  rw [biased_sum (fun k ↦ ((k-1 : ℕ) : ℝ≥0∞)^2)]
  have he (n : ℕ) : ((size n-1 : ℕ) : ℝ≥0∞)^2 * ENNReal.ofReal (weight n) =
      ENNReal.ofReal (3/4) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [size,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat,weight]
    rw [mul_left_comm,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  simp_rw [he]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

theorem spine_second (n : ℕ) :
    (∫⁻ ω : KestenSample, (((ω.1 n).1 - 1 : ℕ) : ℝ≥0∞)^2 ∂kestenLaw critical) = ∞ := by
  let f := fun m : MarkedFamily ↦ ((m.1-1 : ℕ) : ℝ≥0∞)^2
  refine ((critical.markedFamily_at n).lintegral_comp (measurable_of_countable f)).trans ?_
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change (∑' m : (k : ℕ) × Fin k, ((m.1-1 : ℕ) : ℝ≥0∞)^2 * offspring m.1) = _
  rw [ENNReal.tsum_sigma']
  simpa [tsum_fintype,nsmul_eq_mul,mul_assoc] using infinite_second

theorem example_law :
    ∃ p : CriticalOffspring, p.variance = ENNReal.ofReal (3/2) ∧
      ∀ n, (∫⁻ ω : KestenSample, (((ω.1 n).1 - 1 : ℕ) : ℝ≥0∞)^2 ∂kestenLaw p) = ∞ :=
  ⟨critical,variance,spine_second⟩

end BRW.Merged.Mixture
