module

public import BRW.MergedHeatHalves
public import BRW.MergedScheduleUpper

@[expose] public section

/-! The Gaussian estimate of (3.1) by splitting the walk into two
nearly equal parts. The one-step case uses the tail alone. -/

noncomputable section
open LatticeProb
open scoped ENNReal

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem half_point :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n m : ℕ, 1 ≤ m → m ≤ n → n ≤ 3*m → ∀ x z : Site d,
      srwMass m x z ≤ ENNReal.ofReal (K/Real.sqrt n ^ d) := by
  obtain ⟨C,hC,h⟩ := schedule_sup (d := d)
  refine ⟨max 1 (C*2^d),le_max_left _ _,fun n m hm hmn hn x z ↦
    (h m hm x z).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by exact_mod_cast (hm.trans hmn)
  have hs : Real.sqrt n ≤ 2*Real.sqrt m := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hm0.le]
    exact ⟨by positivity,by linarith [show (n:ℝ) ≤ 3*m by exact_mod_cast hn]⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs d) hC.le).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem gaussian_by_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C/Real.sqrt n ^ d * Real.exp (-(dist x y ^ 2)/(8*n))) := by
  obtain ⟨K,hK,h⟩ := half_point (d := d)
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hk : 0 < K := by linarith
  refine ⟨K*4*d,by positivity,fun n hn x y ↦ ?_⟩
  have hr : 0 ≤ dist x y := dist_nonneg
  by_cases hn1 : n = 1
  · subst n
    refine le_trans ?_ ((half_tail (m := 1) hn le_rfl x hr).trans (ENNReal.ofReal_le_ofReal ?_))
    · refine le_trans ?_ (ENNReal.le_tsum (f := fun z ↦ outside 1 x z (dist x y / 2)) y)
      rw [outside,ite_eq_left (by linarith)]
    · rw [Nat.cast_one,Real.sqrt_one,one_pow,div_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd.le) (by positivity)
  let m := n / 2
  let k := n - m
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hk' : 1 ≤ k := by dsimp [k,m]; omega
  have he : m + k = n := by dsimp [k,m]; omega
  have hm' := h n m hm (by omega) (by dsimp [m]; omega) x
  have hk'' := h n k hk' (by omega) (by dsimp [k,m]; omega) y
  have hs := split_walk m k x y hm' hk''
  rw [he] at hs
  refine hs.trans ((mul_le_mul_right (add_le_add
    (half_tail hm (by omega : m ≤ n) x hr) (half_tail hk' (by omega : k ≤ n) y hr)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end BRW.Merged.Heat
