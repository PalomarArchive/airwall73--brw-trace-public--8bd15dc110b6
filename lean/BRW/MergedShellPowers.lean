module

public import BRW.MergedShell
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The radial cutoff and the two competing powers in Dec23 §6.4. -/

noncomputable section
open Filter Asymptotics
open scoped Topology
namespace BRW.Merged
open Simplified
variable [power : ShiftExponent]

theorem ceiling_comparable {R : ℝ} (hR : 1 ≤ R) :
    R^power.value ≤ shellShiftScale R ∧ shellShiftScale R ≤ 2*R^power.value := by
  have hl := Real.one_le_rpow hR power.pos.le
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hl)
  exact ⟨Nat.le_ceil _,hu.le.trans (by linarith)⟩

theorem sublinear_radius :
    (fun R : ℝ ↦ 15 * shellShiftScale R) =o[atTop] (fun R ↦ R) := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr power.lt_one)).const_mul 30
  rw [mul_zero] at ht
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_lt_const hε] with R hR hsmall
  have hp := zero_lt_one.trans_le hR
  have hm := (shellShiftScale_bounds hR).1
  have he : 30 * R^(-(1-power.value)) * R = 30 * R^power.value := by
    rw [mul_assoc,← Real.rpow_add_one hp.ne',show -(1-power.value)+1 = power.value by ring]
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg hp.le]
  have := mul_le_mul_of_nonneg_right hsmall.le hp.le
  rw [he] at this
  linarith [(ceiling_comparable hR).2]

theorem balance_powers {R : ℝ} (hR : 1 ≤ R) :
    let A := R^((2:ℝ)-3*power.value)
    let B := R^(power.value-1)*(Real.log R)^2
    A/8 + B ≤ balance R ∧ balance R ≤ A + 2*B := by
  have hp := zero_lt_one.trans_le hR
  have hm := ceiling_comparable hR
  have hx : 0 < R^power.value := by positivity
  have hy := hx.trans_le hm.1
  have h₁ : R^((2:ℝ)-3*power.value) = R^2/(R^power.value)^3 := by
    rw [Real.rpow_sub hp, mul_comm (3:ℝ), Real.rpow_mul hp.le]
    norm_num
  have h₂ : R^(power.value-1) = R^power.value/R := by rw [Real.rpow_sub hp,Real.rpow_one]
  have hh := sq_nonneg (Real.log R)
  dsimp only [balance]
  rw [h₁,h₂]
  constructor
  · apply add_le_add
    · rw [div_div]
      gcongr
      convert! pow_le_pow_left₀ hy.le hm.2 3 using 1
      ring
    · rw [div_mul_eq_mul_div]
      gcongr
      exact hm.1
  · apply add_le_add
    · gcongr
      exact hm.1
    · rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc]
      gcongr
      exact hm.2

omit power in
theorem balanced_exponent (γ : ℝ) :
    (2-3*γ = γ-1 ↔ γ = 3/4) ∧
    (γ = 3/4 → 2-3*γ = -1/4 ∧ γ-1 = -1/4) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro h; constructor <;> linarith

end BRW.Merged
