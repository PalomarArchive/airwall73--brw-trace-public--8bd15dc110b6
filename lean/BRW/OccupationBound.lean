module

public import BRW.OccupationHeat

@[expose] public section

/-! Transfer a time-weighted simple walk estimate to the Kesten
generation weights `1 + n σ²`. -/

noncomputable section

namespace BRW

open LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d]

theorem occupation_sum_bound (k : ℕ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 < C)
    (hheat : ∀ u : Site d,
      (Summable fun n : ℕ ↦ ((n : ℝ) + 1) * srwHeat d n u) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * srwHeat d n u) ≤ C / (1 + (graphNorm u : ℝ)) ^ k)
    (y v : Site d) :
    (∑' n : ℕ, (1 + n * ENNReal.ofReal a) * srwMass n y v) ≤
      ENNReal.ofReal (((1+a)*C) / (1 + dist y v) ^ k) := by
  let u := y-v
  have hf (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * srwHeat d n u :=
    mul_nonneg (by positivity) (srwHeat_nonneg _ _)
  have hweight (n : ℕ) : 1 + (n : ℝ≥0∞) * ENNReal.ofReal a ≤
      ENNReal.ofReal (1+a) * ENNReal.ofReal ((n : ℝ)+1) := by
    have h : 1 + (n : ℝ)*a ≤ (1+a)*((n : ℝ)+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity)] at hh
    exact hh
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1+a) * ENNReal.ofReal (((n : ℝ)+1) * srwHeat d n u) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [srwMass_eq_srwHeat, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hweight n) (by positivity)
    _ = ENNReal.ofReal ((1+a) * (∑' n : ℕ, ((n : ℝ)+1)*srwHeat d n u)) := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hf (hheat u).1,
        ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (1+a) * (C / (1+(graphNorm u : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left (hheat u).2 (by linarith)
        _ = ((1+a)*C) / (1+(graphNorm u : ℝ)) ^ k := by ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (add_le_add_right (dist_le_graphNorm y v) 1) k

end BRW
