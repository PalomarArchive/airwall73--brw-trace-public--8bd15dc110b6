module

public import BRW.MergedParityTimes

@[expose] public section

/-! Sum only the admissible times in [r², 2r²], then enlarge the
time scale by a fixed factor to include bounded distances. -/

noncomputable section
open LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

def compatible (x y : Site d) (r : ℝ) (n : ℕ) : Prop :=
  r^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*r^2 ∧ (graphNorm (x-y) : ZMod 2) = (n : ZMod 2)

theorem lower_band (hd : 2 ≤ d) :
    ∃ c R : ℝ, 0 < c ∧ 2 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ x y : Site d, dist x y ≤ r →
      ENNReal.ofReal (c/r^(d-2)) ≤
        ∑' n : ℕ, if compatible x y r n then srwMass n x y else 0 := by
  obtain ⟨c,hc,N,h⟩ := schedule_heat (d := d)
  refine ⟨c/(4*2^d),(N:ℝ)+2,by positivity,by simp,fun r hr x y hxy ↦ ?_⟩
  have hr' : 2 ≤ r := by linarith [show 0 ≤ (N:ℝ) by positivity]
  have hr0 : 0 < r := by linarith
  obtain ⟨I,hI,hi⟩ := admissible (by nlinarith : 4 ≤ r^2) (graphNorm (x-y))
  refine le_trans ?_ (ENNReal.sum_le_tsum I)
  calc
    _ = ENNReal.ofReal (r^2/4 * (c / (2*r)^d)) := by
      congr 1
      rw [mul_pow,show r^d = r^(d-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
      field_simp
    _ ≤ ∑ _n ∈ I, ENNReal.ofReal (c / (2*r)^d) := by
      rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hI (by positivity))
    _ ≤ _ := by
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hl,hu,hp⟩ := hi n hn
      have hn' : N ≤ n := by exact_mod_cast (show (N:ℝ) ≤ n by nlinarith)
      have hrn : r ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hl
      have hn2 : Real.sqrt n ≤ 2*r := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
      rw [if_pos (show compatible x y r n from hi n hn)]
      refine le_trans ?_ (h n hn' x y (hxy.trans hrn) hp)
      rw [← sqrt_power,← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hc.le
        (pow_pos (hr0.trans_le hrn) _) (pow_le_pow_left₀ (by positivity) hn2 _))

theorem green_from_times (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Site d,
      ENNReal.ofReal (c/(1+dist x y)^(d-2)) ≤ srwGreen x y := by
  obtain ⟨c,R,hc,hR,h⟩ := lower_band (d := d) hd
  have hR0 : 0 < R := by linarith
  refine ⟨c/R^(d-2),by positivity,fun x y ↦ ?_⟩
  rw [div_div,← mul_pow]
  have hr : R ≤ R * (1+dist x y) := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hxy : dist x y ≤ R * (1+dist x y) := by nlinarith [dist_nonneg (x := x) (y := y)]
  refine (h _ hr x y hxy).trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
  split <;> simp

end BRW.Merged.Heat
