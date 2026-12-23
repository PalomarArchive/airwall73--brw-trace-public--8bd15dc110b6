module

public import BRW.Tree

@[expose] public section

/-! The three-point family in the discussion of Theorem 1.1. -/

noncomputable section
open scoped ENNReal

namespace BRW.Merged

def binaryMass (δ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal δ else
  if k = 1 then ENNReal.ofReal (1 - 2*δ) else
  if k = 2 then ENNReal.ofReal δ else 0

theorem binary_sum (δ : ℝ) (f : ℕ → ℝ≥0∞) :
    (∑' k, f k * binaryMass δ k) =
    f 0 * ENNReal.ofReal δ + (f 1 * ENNReal.ofReal (1-2*δ) + f 2 * ENNReal.ofReal δ) := by
  rw [tsum_eq_sum (s := {0,1,2})]
  · simp [binaryMass]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [binaryMass,hi.1,hi.2.1,hi.2.2]

variable {δ : ℝ}

theorem binary_total (h : 0 ≤ δ) (hu : δ ≤ 1/2) : (∑' k, binaryMass δ k) = 1 := by
  have he := binary_sum δ (fun _ ↦ 1)
  simp only [one_mul] at he
  have hp : 0 ≤ 1-2*δ := by linarith
  rw [he, ← ENNReal.ofReal_add hp h, ← ENNReal.ofReal_add h (add_nonneg hp h),
    show δ + (1 - 2*δ + δ) = 1 by ring, ENNReal.ofReal_one]

def binaryLaw (h : 0 ≤ δ) (hu : δ ≤ 1/2) : PMF ℕ :=
  ⟨binaryMass δ, ENNReal.summable.hasSum_iff.mpr (binary_total h hu)⟩

theorem binary_mean (h : 0 ≤ δ) (hu : δ ≤ 1/2) :
    (∑' k : ℕ, (k : ℝ≥0∞) * binaryLaw h hu k) = 1 := by
  change (∑' k : ℕ, (k : ℝ≥0∞) * binaryMass δ k) = 1
  rw [binary_sum δ (fun k ↦ k)]
  norm_num
  rw [two_mul (ENNReal.ofReal δ), ← ENNReal.ofReal_add h h,
    ← ENNReal.ofReal_add (by linarith : 0 ≤ 1-2*δ) (add_nonneg h h),
    show 1 - 2*δ + (δ+δ) = 1 by ring, ENNReal.ofReal_one]

theorem binary_variance (h : 0 ≤ δ) (hu : δ ≤ 1/2) :
    centeredSecondMoment (binaryLaw h hu) = ENNReal.ofReal (2*δ) := by
  change (∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1)^2) * binaryMass δ k) = _
  rw [binary_sum]
  norm_num
  simp only [two_mul,ENNReal.ofReal_add h h]

def binary (h : 0 < δ) (hu : δ ≤ 1/2) : CriticalOffspring where
  μ := binaryLaw h.le hu
  critical := binary_mean h.le hu
  variance_pos := by rw [binary_variance]; exact ENNReal.ofReal_pos.mpr (by positivity)
  variance_lt_top := by rw [binary_variance]; exact ENNReal.ofReal_lt_top

end BRW.Merged
