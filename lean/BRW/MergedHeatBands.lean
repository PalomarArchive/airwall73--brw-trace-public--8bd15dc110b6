module

public import BRW.MergedHeatShort

@[expose] public section

/-! Time intervals (r²/2^(j+1),r²/2^j] and their summable bounds.
The factor 2⁻ʲ comes from the number of positive integer indices. -/

noncomputable section
open LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

def band (x y : Site d) (j : ℕ) :=
  let r := 1 + dist x y
  ∑' n : ℕ, if r^2/2^(j+1) < n ∧ (n : ℝ) ≤ r^2/2^j then srwMass n x y else 0

theorem dyadic (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d, let r := 1 + dist x y
      (∀ j : ℕ, band x y j ≤ ENNReal.ofReal ((1/2:ℝ)^j * (C/r^(d-2)))) ∧
      (∑' j, band x y j) ≤ ENNReal.ofReal (2*C/r^(d-2)) := by
  obtain ⟨C,hC,h⟩ := spatial_uniform (d := d)
  refine ⟨C,hC,fun x y ↦ ?_⟩
  intro r
  have hr : 0 < r := by dsimp [r]; positivity
  have hb (j : ℕ) : band x y j ≤ ENNReal.ofReal ((1/2:ℝ)^j * (C/r^(d-2))) := by
    let a := r^2/2^j
    have ha : 0 ≤ a := by dsimp [a]; positivity
    let I := Icc 1 ⌊a⌋₊
    have hi (n : ℕ) (hn : r^2/2^(j+1) < n ∧ (n:ℝ) ≤ a) : n ∈ I := by
      unfold I
      rw [mem_Icc]
      exact ⟨Nat.one_le_iff_ne_zero.mpr (by
        rintro rfl
        exact hn.1.not_ge (by simp; positivity)), (Nat.le_floor_iff ha).mpr hn.2⟩
    change (∑' n : ℕ, if r^2/2^(j+1) < n ∧ (n:ℝ) ≤ a then srwMass n x y else 0) ≤ _
    rw [tsum_eq_sum (s := I) fun n hn ↦ ite_eq_right (mt (hi n) hn)]
    refine le_trans (b := ∑ _n ∈ I, ENNReal.ofReal (C/r^d)) (sum_le_sum ?_) ?_
    · intro n hn
      split
      · exact h n (mem_Icc.mp hn).1 x y
      · exact zero_le
    · have hid : I.card = ⌊a⌋₊ := by simp [I,Nat.card_Icc]
      rw [sum_const,hid,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le ha) (by positivity : 0 ≤ C/r^d)).trans_eq ?_
      dsimp [a]
      rw [show r^d = r^(d-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hd],div_pow,one_pow]
      field_simp
  refine ⟨hb,(ENNReal.tsum_le_tsum hb).trans_eq ?_⟩
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs.mul_right _),
    tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  ring

end BRW.Merged.Heat
