module

public import BRW.MergedLowTime

@[expose] public section

/-! A triangular bound for all ordered pairs of visit times.
The later time pays the uniform heat kernel estimate. -/

noncomputable section
open Finset
open scoped ENNReal

namespace BRW.Merged.Low

def row (b : ℕ → ℝ≥0∞) (N i : ℕ) := ∑ j ∈ range N, if i ≤ j then b j else 0

def cumulative (b : ℕ → ℝ≥0∞) (N k : ℕ) := ∑ i ∈ range k, row b N i

def budget (b : ℕ → ℝ≥0∞) (N : ℕ) := ∑ j ∈ range N, (j+1 : ℝ≥0∞) * b j

theorem cumulative_le (b : ℕ → ℝ≥0∞) (N k : ℕ) : cumulative b N k ≤ budget b N := by
  unfold cumulative row budget
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_filter]
  calc
    _ ≤ ∑ _i ∈ range (j+1), b j := sum_le_sum_of_subset fun i hi ↦
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    _ = _ := by simp [nsmul_eq_mul]

theorem square_rows {b f : ℕ → ℝ≥0∞} (hf : ∀ j, f j ≤ b j) {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ range n, f i)^2 ≤ 2 * ∑ i ∈ range n, f i * row b N i := by
  let A (i j : ℕ) := f i * (if i ≤ j then b j else 0)
  have he (i j : ℕ) : f i * f j ≤ A i j + A j i := by
    rcases le_total i j with h|h
    · refine le_trans ?_ le_self_add
      unfold A
      rw [ite_eq_left h]
      exact mul_le_mul_right (hf j) _
    · refine le_trans ?_ le_add_self
      unfold A
      rw [ite_eq_left h,mul_comm]
      exact mul_le_mul_right (hf i) _
  rw [sq,sum_mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, (A i j + A j i) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j
    _ = 2 * ∑ i ∈ range n, ∑ j ∈ range n, A i j := by
      simp_rw [sum_add_distrib]
      rw [two_mul]
      exact congrArg (_ + ·) sum_comm
    _ ≤ _ := by
      refine mul_le_mul_right (sum_le_sum fun i _ ↦ ?_) _
      rw [row,mul_sum]
      exact sum_le_sum_of_subset (range_mono hn)

end BRW.Merged.Low
