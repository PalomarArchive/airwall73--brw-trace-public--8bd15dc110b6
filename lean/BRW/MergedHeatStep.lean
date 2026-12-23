module

public import BRW.MergedGreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import all BRW.OccupationHeat

@[expose] public section

/-! Coordinate exponential moments for one spatial step. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Heat
open private srwStep_eq_dir_sum from BRW.OccupationHeat

variable {d : ℕ} [NeZero d]

theorem step_average (x : Site d) (f : Site d → ℝ≥0∞) :
    (∑' y, srwStep x y * f y) =
      (∑ a : Dir d, f (x + dirVec a)) / (2*(d : ℝ≥0∞)) := by
  simp_rw [srwStep_eq_dir_sum,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm,tsum_fintype,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  simp [eq_sub_iff_add_eq,ite_mul,mul_comm]

def tilt (i : Fin d) (t : ℝ) (x y : Site d) :=
  ENNReal.ofReal (Real.exp (t*((y i:ℝ) - x i)))

theorem tilt_add (i : Fin d) (t : ℝ) (x y z : Site d) :
    tilt i t x z = tilt i t x y * tilt i t y z := by
  rw [tilt,tilt,tilt,← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
  congr 2
  ring

theorem tilt_step (i : Fin d) (t : ℝ) (x : Site d) :
    (∑' y, srwStep x y * tilt i t x y) ≤ ENNReal.ofReal (Real.exp (t^2/2)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have he (j : Fin d) : (∑ b : Bool, Real.exp (t*(dirVec (j,b) i:ℝ))) ≤
      2 * Real.exp (t^2/2) := by
    rw [Fintype.sum_bool,dirVec_eq_unit,dirVec_eq_neg_unit,Pi.neg_apply,Int.cast_neg]
    by_cases h : i = j
    · subst j
      simp only [unit,Pi.single_eq_same,Int.cast_one,mul_one,mul_neg]
      have hc := Real.cosh_le_exp_half_sq t
      rw [Real.cosh_eq] at hc
      linarith
    · simp only [unit,Pi.single_eq_of_ne h,Int.cast_zero,mul_zero,neg_zero,Real.exp_zero]
      linarith [Real.one_le_exp (by positivity : 0 ≤ t^2/2)]
  rw [step_average]
  simp only [tilt,Pi.add_apply,Int.cast_add,add_sub_cancel_left]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  have he' : ENNReal.ofReal (2*(d:ℝ)) = 2*(d : ℝ≥0∞) := by simp
  rw [← he',← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity),Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) fun j _ ↦ he j).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end BRW.Merged.Heat
