module

public import BRW.SpineMoment
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! An explicit heavy-tailed critical example for the warning before §6.1.
Choose n with probability (3/4) (1/4)^n. Given n, have 2^n+1 children
with probability 1/(2^n+1), and otherwise none. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BRW.Merged.Mixture

def size (n : ℕ) : ℕ := 2^n+1
def weight (n : ℕ) : ℝ := 3/4 * (1/4 : ℝ)^n

theorem size_pos (n : ℕ) : 0 < (size n : ℝ) := by unfold size; positivity
theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

def component (n k : ℕ) : ℝ≥0∞ :=
  (if k = 0 then ENNReal.ofReal (weight n * (1 - 1/(size n : ℝ))) else 0) +
  (if k = size n then ENNReal.ofReal (weight n / size n) else 0)

def mass (k : ℕ) := ∑' n, component n k

theorem split_sum (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k * mass k) =
      ∑' n, (f 0 * ENNReal.ofReal (weight n * (1 - 1/(size n : ℝ))) +
        f (size n) * ENNReal.ofReal (weight n / size n)) := by
  simp_rw [mass,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  simp only [component,mul_add,mul_ite,mul_zero,ENNReal.tsum_add]
  simp

theorem geometric (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑' n : ℕ, ENNReal.ofReal (3/4 * r^n)) = ENNReal.ofReal (3/4 * (1-r)⁻¹) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one hr hr').mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one hr hr']

theorem weight_sum : (∑' n, ENNReal.ofReal (weight n)) = 1 := by
  unfold weight
  rw [geometric _ (by norm_num) (by norm_num)]
  norm_num

private theorem zero_mass_nonneg (n : ℕ) :
    0 ≤ weight n * (1 - 1/(size n : ℝ)) := by
  have h : 1 ≤ (size n : ℝ) := by unfold size; push_cast; linarith [show (0:ℝ) ≤ 2^n by positivity]
  exact mul_nonneg (weight_pos n).le (sub_nonneg.mpr ((div_le_iff₀ (size_pos n)).mpr
    (by simpa using h)))

theorem total : (∑' k : ℕ, mass k) = 1 := by
  have h := split_sum (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h,← weight_sum]
  refine tsum_congr fun n ↦ ?_
  have hs := size_pos n
  rw [← ENNReal.ofReal_add (zero_mass_nonneg n) (div_nonneg (weight_pos n).le hs.le)]
  congr 1
  field_simp
  ring

def offspring : PMF ℕ := ⟨mass,ENNReal.summable.hasSum_iff.mpr total⟩

theorem biased_sum (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, (k : ℝ≥0∞) * f k * offspring k) =
      ∑' n, f (size n) * ENNReal.ofReal (weight n) := by
  change (∑' k : ℕ, (k : ℝ≥0∞) * f k * mass k) = _
  rw [split_sum (fun k ↦ (k : ℝ≥0∞) * f k)]
  apply tsum_congr
  intro n
  have hs := size_pos n
  rw [Nat.cast_zero,zero_mul,zero_mul,zero_add,mul_comm (size n : ℝ≥0∞),mul_assoc,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hs.le,
    show (size n : ℝ) * (weight n / size n) = weight n by field_simp]

theorem mean : (∑' k : ℕ, (k : ℝ≥0∞) * offspring k) = 1 := by
  simpa only [mul_one,one_mul,weight_sum] using biased_sum (fun _ ↦ 1)

theorem variance : centeredSecondMoment offspring = ENNReal.ofReal (3/2) := by
  change (∑' k : ℕ, ENNReal.ofReal (((k : ℝ)-1)^2) * mass k) = _
  rw [split_sum (fun k ↦ ENNReal.ofReal (((k : ℝ)-1)^2))]
  have he := geometric (1/2) (by norm_num) (by norm_num)
  rw [show (3 / 4 : ℝ) * (1 - 1/2)⁻¹ = 3/2 by norm_num] at he
  refine Eq.trans (tsum_congr fun n ↦ ?_) he
  have hs := size_pos n
  have hw := weight_pos n
  rw [Nat.cast_zero,zero_sub,neg_sq,one_pow,ENNReal.ofReal_one,one_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_add (zero_mass_nonneg n) (by positivity)]
  congr 1
  calc
    _ = weight n * ((size n : ℝ) - 1) := by field_simp; ring
    _ = _ := by
      simp only [weight,size,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
        add_sub_cancel_right,mul_assoc,← mul_pow]
      norm_num

def critical : CriticalOffspring where
  μ := offspring
  critical := mean
  variance_pos := by rw [variance]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  variance_lt_top := by rw [variance]; exact ENNReal.ofReal_lt_top

end BRW.Merged.Mixture
