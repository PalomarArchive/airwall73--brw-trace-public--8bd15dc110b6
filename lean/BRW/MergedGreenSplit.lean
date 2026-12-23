module

public import BRW.MergedGreen

@[expose] public section

/-! The middle expression in (3.2) with the maximum-norm cutoff.
The tail term uses (√n)⁻⁽ᵈ⁻²⁾ = n^(1-d/2) for positive n. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal

namespace BRW.Merged

def heatTail (d : ℕ) (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if r^2 < n then ENNReal.ofReal (Real.sqrt (n : ℝ) ^ (d-2))⁻¹ else 0

theorem heat_tail_bound {d : ℕ} (hd : 5 ≤ d) {r : ℝ} (hr : 1 ≤ r) :
    (∑' n, heatTail d r n) ≤ ENNReal.ofReal (6/r^(d-4)) := by
  let m := ⌊r^2⌋₊ + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hs : r ≤ Real.sqrt (m : ℝ) :=
    Real.le_sqrt_of_sq_le (by dsimp [m]; push_cast; exact (Nat.lt_floor_add_one _).le)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have he : (range N).filter (fun n : ℕ ↦ r^2 < (n : ℝ)) = Ico m N := by
    ext n
    rw [mem_filter,mem_range,mem_Ico]
    exact and_comm.trans (and_congr (Nat.floor_lt (sq_nonneg r)).symm Iff.rfl)
  simp only [heatTail,← sum_filter,he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show d-2 = d-4+2 by omega]
  refine (sum_Ico_inv_sqrt_pow_le' (show 1 ≤ d-4 by omega) hm N).trans ?_
  have hr' : 0 < r := by linarith
  gcongr

theorem green_time_split {d : ℕ} [NeZero d] (hd : 5 ≤ d) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ x y : Site d, let r := 1 + dist x y
      (∑' n : ℕ, ((n : ℝ≥0∞)+1)*srwMass n x y) ≤
        ENNReal.ofReal (2*r^2) * srwGreen x y + ENNReal.ofReal C * (∑' n, heatTail d r n) ∧
      ENNReal.ofReal (2*r^2) * srwGreen x y + ENNReal.ofReal C * (∑' n, heatTail d r n) ≤
        ENNReal.ofReal (D/r^(d-4)) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+5 := ⟨d-5,by omega⟩
  obtain ⟨_,B,_,hB,hG⟩ := green_two_sided hd
  have hc := diagConst_pos (k+5)
  let C := 2 * diagConst (k+5)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,2*B+C*6,hC,by positivity,fun x y ↦ ?_⟩
  intro r
  have hr : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' : 0 < r := by linarith
  constructor
  · rw [srwGreen,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    by_cases hn : r^2 < (n : ℝ)
    · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn; nlinarith)
      rw [srwMass_eq_srwHeat,heatTail,ite_eq_left hn,← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity)
        zero_le_one,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (weighted_srwHeat_far_le k hn' _)
    · refine le_trans (mul_le_mul_left ?_ _) (le_add_of_nonneg_right bot_le)
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · refine (add_le_add (mul_le_mul_right (hG x y).2 _)
      (mul_le_mul_right (heat_tail_bound hd hr) _)).trans ?_
    change ENNReal.ofReal (2*r^2) * ENNReal.ofReal (B/r^(k+5-2)) + _ ≤ _
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    rw [show k+5-2 = k+5-4+2 by omega,pow_add]
    field_simp

end BRW.Merged
