module

public import BRW.MergedHeatBands
public import BRW.MergedHeatLong

@[expose] public section

/-! Cover all positive times by the short dyadic bands and the long
tail. The initial atom is only present on the diagonal. -/

noncomputable section
open LatticeProb
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem time_cover (x y : Site d) :
    let r := 1 + dist x y
    srwGreen x y ≤ srwMass 0 x y + (∑' j, band x y j) +
      ∑' n : ℕ, if r^2 ≤ (n:ℝ) then srwMass n x y else 0 := by
  intro r
  let B (j n : ℕ) := if r^2 / 2^(j+1) < (n:ℝ) ∧ (n:ℝ) ≤ r^2 / 2^j then
    srwMass n x y else 0
  change (∑' n, srwMass n x y) ≤ srwMass 0 x y + (∑' j, ∑' n, B j n) + _
  rw [ENNReal.tsum_comm,add_assoc,← ENNReal.tsum_add]
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  apply add_le_add_right
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (f := Nat.succ) Nat.succ_injective _)
  apply ENNReal.tsum_le_tsum
  intro m
  let n := m+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  by_cases h : r^2 ≤ n
  · apply le_add_left
    rw [ite_eq_left h]
  · have ha : 1 ≤ r^2/n := (one_le_div hn).mpr (le_of_not_ge h)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ) < 2)
    have h₁ : r^2/2^(j+1) < n := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ hn).mp hj'
    have h₂ : (n:ℝ) ≤ r^2/2^j := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (le_div_iff₀ hn).mp hj
    apply le_add_right
    refine le_trans ?_ (ENNReal.le_tsum (f := fun j ↦ B j n) j)
    unfold B
    rw [ite_eq_left ⟨h₁,h₂⟩]

theorem green_from_bands (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      srwGreen x y ≤ ENNReal.ofReal (C/(1+dist x y)^(d-2)) := by
  obtain ⟨C,hC,h⟩ := dyadic (d := d) (by omega)
  obtain ⟨K,hK,hu⟩ := large_times (d := d) hd
  refine ⟨1+2*C+K,by positivity,fun x y ↦ ?_⟩
  let r := 1 + dist x y
  have hr : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' : 0 < r := by linarith
  have h0 : srwMass 0 x y ≤ ENNReal.ofReal (1/r^(d-2)) := by
    by_cases he : x = y
    · simp [he,r,srwMass]
    · simp [srwMass,he]
  refine (time_cover x y).trans ((add_le_add (add_le_add h0 (h x y).2)
    (hu _ hr x y)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  change ENNReal.ofReal (1/r^(d-2)+2*C/r^(d-2)+K*r^((2:ℝ)-d)) =
    ENNReal.ofReal ((1+2*C+K)/r^(d-2))
  rw [show (2:ℝ)-d = -((d-2 : ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Real.rpow_neg hr'.le,Real.rpow_natCast,← div_eq_mul_inv,← add_div,← add_div]

end BRW.Merged.Heat
