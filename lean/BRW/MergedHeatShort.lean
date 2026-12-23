module

public import BRW.MergedGreen

@[expose] public section

/-! Uniform pointwise decay in the spatial variable, enough to sum
the short-time dyadic ranges in §3.1. The diagonal is allowed. -/

noncomputable section
open LatticeProb
open scoped ENNReal

namespace BRW.Merged.Heat
variable {d : ℕ}

theorem spatial_exp (d : ℕ) {c u s : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hs : 1 ≤ s) :
    Real.exp (-(c * u^2) / s^2) * (1+u)^d ≤
      (d.factorial : ℝ) * Real.exp (2*c) * s^d / c^d := by
  have hs' : 0 < s := by linarith
  have h : c*(1+u)/s ≤ 2*c + c*u^2/s^2 := by
    field_simp
    nlinarith [sq_nonneg (u-s),sq_nonneg (s-1)]
  have hh := (Real.pow_div_factorial_le_exp _
    (show 0 ≤ c*(1+u)/s by positivity) d).trans (Real.exp_le_exp.mpr h)
  rw [Real.exp_add,div_pow,mul_pow] at hh
  rw [neg_div,Real.exp_neg]
  have hd : 0 < (d.factorial : ℝ) := by positivity
  have he : 0 < Real.exp (c*u^2/s^2) := Real.exp_pos _
  field_simp at hh ⊢
  exact hh

variable [NeZero d]

theorem spatial_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C / (1+dist x y)^d) := by
  obtain ⟨c,K,hc,hK,h⟩ := gaussian_upper (d := d)
  let C := K * d.factorial * Real.exp (2*c) / c^d
  refine ⟨C,by dsimp [C]; positivity,fun n hn x y ↦
    (h n hn x y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := by exact Real.one_le_sqrt.mpr hn'
  have hh := spatial_exp d hc (dist_nonneg (x := x) (y := y)) hs
  rw [Real.sq_sqrt (by positivity)] at hh
  have hn0 : 0 < Real.sqrt n := by linarith
  rw [le_div_iff₀ (by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  dsimp [C]
  field_simp

end BRW.Merged.Heat
