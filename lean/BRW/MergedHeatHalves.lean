module

public import BRW.MergedHeatTail

@[expose] public section

/-! Split the transition probability at any intermediate time. One
part has displacement at least half the distance to the endpoint. -/

noncomputable section
open LatticeProb
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem symmetric (n : ℕ) (x y : Site d) : srwMass n x y = srwMass n y x := by
  rw [srwMass_eq_srwHeat,srwMass_eq_srwHeat,← neg_sub y x,srwHeat_neg]

theorem split_walk (m k : ℕ) (x y : Site d) {A : ℝ≥0∞}
    (hm : ∀ z, srwMass m x z ≤ A) (hk : ∀ z, srwMass k y z ≤ A) :
    srwMass (m+k) x y ≤ A * ((∑' z, outside m x z (dist x y / 2)) +
      (∑' z, outside k y z (dist x y / 2))) := by
  rw [← srwMass_add,← ENNReal.tsum_add,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [symmetric k z y,mul_add]
  by_cases h : dist x y / 2 ≤ dist x z
  · apply le_add_right
    rw [outside,ite_eq_left h,mul_comm]
    exact mul_le_mul_left (hk z) _
  · have h' : dist x y / 2 ≤ dist y z := by
      linarith [dist_triangle x z y,dist_comm z y]
    apply le_add_left
    rw [outside,ite_eq_left h']
    exact mul_le_mul_left (hm z) _

theorem half_tail {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : Site d) {r : ℝ} (hr : 0 ≤ r) :
    (∑' z, outside m x z (r/2)) ≤ ENNReal.ofReal (2*d*Real.exp (-(r^2)/(8*n))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine (walk_tail m hm x (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2))).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff,
    show (r/2)^2/(2*m:ℝ) = r^2/(8*m) by field_simp; ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by norm_num))

end BRW.Merged.Heat
