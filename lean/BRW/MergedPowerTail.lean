module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! The series tail in (3.2). Blocks of length ⌈u⌉ avoid a rounding
loss for a real threshold. -/

noncomputable section
open scoped ENNReal

namespace BRW.Merged.Heat

def tail (a u : ℝ) := ∑' n : ℕ, if u ≤ n then ENNReal.ofReal ((n : ℝ)^a) else 0

theorem tail_le {a u : ℝ} (ha : a < -1) (hu : 1 ≤ u) :
    tail a u ≤ ENNReal.ofReal ((∑' k : ℕ, (k : ℝ)^a) * u^(a+1)) := by
  let N := ⌈u⌉₊
  have hn : u ≤ N := Nat.le_ceil u
  have hn' : 0 < (N : ℝ) := zero_lt_one.trans_le (hu.trans hn)
  let _ : NeZero N := ⟨(show 0 < N by exact_mod_cast hn').ne'⟩
  have hs := Real.summable_nat_rpow.mpr ha
  have h (k : ℕ) (i : Fin N) :
      (if u ≤ ((k*N+i.val : ℕ) : ℝ) then ENNReal.ofReal (((k*N+i.val : ℕ) : ℝ)^a) else 0)
      ≤ ENNReal.ofReal ((k : ℝ)^a) * ENNReal.ofReal ((N : ℝ)^a) := by
    split
    · rename_i ht
      have hk : 0 < k := by
        by_contra! h
        have hz := Nat.eq_zero_of_le_zero h
        simp only [hz,zero_mul,zero_add] at ht
        exact (Nat.lt_ceil.mp i.isLt).not_ge ht
      rw [← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow (by positivity) hn'.le]
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; simp) (by linarith)
    · exact zero_le
  rw [tail,← (Nat.divModEquiv N).symm.tsum_eq,ENNReal.tsum_prod']
  refine le_trans (ENNReal.tsum_le_tsum fun k ↦ ENNReal.tsum_le_tsum fun i ↦ h k i) ?_
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs,mul_left_comm,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_comm (N : ℝ),
    ← Real.rpow_add_one hn'.ne']
  have hsum : 0 ≤ ∑' k : ℕ, (k : ℝ)^a := tsum_nonneg fun _ ↦ by positivity
  rw [← ENNReal.ofReal_mul hsum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hu) hn (by linarith)) hsum)

end BRW.Merged.Heat
