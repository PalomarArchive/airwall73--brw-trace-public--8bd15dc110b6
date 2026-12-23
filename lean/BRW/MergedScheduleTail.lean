module

public import BRW.MergedGreen
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Coordinate choices in the explanation of (3.1). In the first n-d
choices we still require n/(2d) updates in each coordinate. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

def typical (d n r : ℕ) :=
  univ.filter fun c : Fin r → Fin d ↦ ∀ i, (n : ℝ)/(2*d) ≤ cnt c i

theorem binomial (r : ℕ) (i : Fin d) (a : ℝ) :
    (∑ c : Fin r → Fin d, if (cnt c i : ℝ) < a then (1 : ℝ) else 0) ≤
      (d : ℝ)^r * Real.exp (a - 3*r/(5*(d : ℝ))) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.pos d)
  have hex : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have hu : Real.exp (-1) + (d-1 : ℝ) ≤ d * Real.exp (-3/(5*d : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le)
    rw [mul_add,mul_one,show (d : ℝ)*(-3/(5*d)) = -3/5 by field_simp]
    linarith
  calc
    _ ≤ ∑ c : Fin r → Fin d, Real.exp a * Real.exp (-1)^(cnt c i) := by
      refine sum_le_sum fun c _ ↦ ?_
      rw [← Real.exp_nat_mul,← Real.exp_add]
      split
      · rename_i h
        exact Real.one_le_exp (by linarith)
      · exact (Real.exp_pos _).le
    _ ≤ Real.exp a * ((d : ℝ) * Real.exp (-3/(5*d : ℝ)))^r := by
      rw [← mul_sum,sum_pow_cnt]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hd')) hu _) (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul,mul_left_comm,← Real.exp_add]
      congr 2
      ring

theorem schedule_tail (n r : ℕ) (hn : n ≤ r + d) :
    ((univ \ typical d n r).card : ℝ) / (d : ℝ)^r ≤
      (d : ℝ) * Real.exp (3/5) * Real.exp (-(n : ℝ)/(10*d)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  let B := univ \ typical d n r
  let a := (n : ℝ)/(2*d)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = ∑ c : Fin r → Fin d, if c ∈ B then (1 : ℝ) else 0 := by
      rw [← sum_filter,Finset.filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ c : Fin r → Fin d, ∑ i : Fin d, if (cnt c i : ℝ) < a then (1 : ℝ) else 0 := by
      refine sum_le_sum fun c _ ↦ ?_
      split
      · rename_i h
        have he : ¬ ∀ i, a ≤ cnt c i := fun hh ↦
          (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
        push Not at he
        obtain ⟨i,hi⟩ := he
        have hold := single_le_sum (f := fun j ↦ if (cnt c j : ℝ) < a then (1:ℝ) else 0)
          (fun _ _ ↦ by split <;> simp) (mem_univ i)
        rwa [ite_eq_left hi] at hold
      · exact sum_nonneg fun _ _ ↦ by split <;> simp
    _ ≤ ∑ _i : Fin d, (d : ℝ)^r * Real.exp (a - 3*r/(5*(d:ℝ))) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ binomial r i a
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm (d:ℝ),
        mul_comm _ ((d:ℝ)^r),mul_assoc (d:ℝ) (Real.exp _),← Real.exp_add]
      gcongr
      dsimp [a]
      field_simp
      linarith [show (n:ℝ) ≤ r+d by exact_mod_cast hn]

end BRW.Merged.Heat
