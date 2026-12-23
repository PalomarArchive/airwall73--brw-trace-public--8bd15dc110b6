module

public import BRW.MergedContactSums

@[expose] public section

/-! The full height sum on the far side has no cutoff. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Contact

def weight (x m : ℕ) := ENNReal.ofReal (1 / ((x:ℝ)+1+m)^3)

theorem sum_far (x : ℕ) :
    (∑' b : ℕ, ∑' k : ℕ, weight x (b+1+k)) ≤ ((x:ℝ≥0∞)+1)⁻¹ := by
  rw [group_by_sum]
  have he (m : ℕ) : (m:ℝ≥0∞) * weight x m =
      ENNReal.ofReal (m / ((x:ℝ)+1+m)^3) := by
    rw [weight,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]
  simp_rw [he]
  refine (reciprocal_cubic (u := (x:ℝ)+1) (by simp)).trans_eq ?_
  rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one]

def majorant (n L : ℕ) := ∑' a : Fin (n+1), ∑' j : Fin (L+1), ∑' b : ℕ, ∑' k : ℕ,
  weight (a.val+j.val) (b+1+k)

theorem sum_heights (n L : ℕ) :
    majorant n L ≤
      ∑' a : Fin (n+1), ∑' j : Fin (L+1), (((a.val+j.val : ℕ) : ℝ≥0∞)+1)⁻¹ :=
  ENNReal.tsum_le_tsum fun _ ↦ ENNReal.tsum_le_tsum fun _ ↦ sum_far _

theorem sum_linear (n L : ℕ) :
    majorant n L ≤ ((n+L+1 : ℕ) : ℝ≥0∞) :=
  (sum_heights n L).trans (finite_sum n L)

end BRW.Merged.Contact
