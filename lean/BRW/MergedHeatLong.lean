module

public import BRW.MergedPowerTail
public import BRW.MergedGreenSplit

@[expose] public section

/-! The large times of §3.1 and the literal real-power form of
(3.1)–(3.2). The maximum norm is the lattice metric throughout. -/

noncomputable section
open LatticeProb
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem sqrt_power {n : ℕ} :
    (Real.sqrt (n : ℝ)^d)⁻¹ = (n : ℝ)^(-((d : ℝ)/2)) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity),
    show 1/(2 : ℝ)*d=d/2 by ring,Real.rpow_neg (by positivity)]

theorem gaussian :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C * (n : ℝ)^(-((d : ℝ)/2)) *
        Real.exp (-(c * dist x y ^ 2) / n)) := by
  obtain ⟨c,C,hc,hC,h⟩ := gaussian_upper (d := d)
  refine ⟨c,C,hc,hC,fun n hn x y ↦ ?_⟩
  simpa only [div_eq_mul_inv,sqrt_power] using h n hn x y

theorem point_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C * (n : ℝ)^(-((d : ℝ)/2))) := by
  obtain ⟨c,C,hc,hC,h⟩ := gaussian (d := d)
  refine ⟨C,hC,fun n hn x y ↦ (h n hn x y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he : Real.exp (-(c * dist x y ^ 2) / n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (by positivity)) (by positivity))
  exact mul_le_of_le_one_right (by positivity) he

theorem large_times (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r → ∀ x y : Site d,
      (∑' n : ℕ, if r^2 ≤ n then srwMass n x y else 0) ≤
        ENNReal.ofReal (K*r^((2:ℝ)-d)) := by
  obtain ⟨C,hC,h⟩ := point_upper (d := d)
  let a := -((d : ℝ)/2)
  let B := ∑' k : ℕ, (k : ℝ)^a
  have hb : 0 ≤ B := tsum_nonneg fun k ↦ by positivity
  have ha : a < -1 := by dsimp [a]; linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  refine ⟨C*(1+B),by positivity,fun r hr x y ↦ ?_⟩
  calc
    _ ≤ ENNReal.ofReal C * tail a (r^2) := by
      rw [tail,← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      split
      · rename_i hn
        rw [← ENNReal.ofReal_mul hC.le]
        exact h n (by exact_mod_cast (show (1:ℝ) ≤ n by nlinarith)) x y
      · exact zero_le
    _ ≤ _ := by
      refine (mul_le_mul_right (tail_le ha (by nlinarith : 1 ≤ r^2)) _).trans ?_
      rw [← ENNReal.ofReal_mul hC.le,← Real.rpow_natCast_mul (by linarith : 0 ≤ r),
        show ((2:ℕ):ℝ)*(a+1)=2-d by dsimp [a]; norm_num; ring,← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) hC.le) (by positivity))

omit [NeZero d] in
theorem tail_eq (hd : 2 ≤ d) (r : ℝ) :
    (∑' n, heatTail d r n) =
      ∑' n : ℕ, if r^2 < n then ENNReal.ofReal ((n : ℝ)^(1-(d:ℝ)/2)) else 0 := by
  apply tsum_congr
  intro n
  simp only [heatTail,sqrt_power,Nat.cast_sub hd,Nat.cast_ofNat,
    show -(((d : ℝ)-2)/2)=1-d/2 by ring]

end BRW.Merged.Heat
