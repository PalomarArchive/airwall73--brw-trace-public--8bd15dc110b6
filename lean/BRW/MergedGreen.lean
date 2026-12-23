module

public import BRW.OrdinaryPoint
import all BRW.OrdinaryPoint

@[expose] public section

/-! Dec23 (3.1)–(3.2) in the maximum norm of the paper, including the diagonal. -/

noncomputable section
open LatticeProb
open scoped ENNReal

namespace BRW.Merged
open private green_real green_lower_graph green_pair_bound green_symm from BRW.OrdinaryPoint

variable {d : ℕ}

theorem graph_le_max (x y : Site d) : (graphNorm (x-y) : ℝ) ≤ d * dist x y := calc
  _ = ∑ i : Fin d, dist (x i) (y i) := by
    simp only [graphNorm, Nat.cast_sum, Int.dist_eq', Pi.sub_apply,
      Int.abs_eq_natAbs, Int.cast_natCast]
  _ ≤ ∑ _ : Fin d, dist x y := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i
  _ = _ := by simp

variable [NeZero d]

theorem gaussian_upper :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C / (Real.sqrt n)^d *
        Real.exp (-(c * dist x y ^ 2) / n)) := by
  have hC := diagConst_pos d
  refine ⟨1 / (8 * (1 + 2 * (d : ℝ))), diagConst d, by positivity, hC, fun n hn x y ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [srwMass_eq_srwHeat]
  apply ENNReal.ofReal_le_ofReal
  refine (srwHeat_gauss_sqrt (NeZero.pos d) hn (x-y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  calc
    _ = dist x y ^ 2 / (8 * ((n : ℝ) + 2 * d * n)) := by field_simp
    _ ≤ _ := by
      have hdn := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2 * (d : ℝ) by positivity)
      rw [mul_one] at hdn
      have hxy := dist_le_graphNorm x y
      gcongr

theorem green_two_sided (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Site d,
      ENNReal.ofReal (c / (1 + dist x y)^(d-2)) ≤ srwGreen x y ∧
      srwGreen x y ≤ ENNReal.ofReal (C / (1 + dist x y)^(d-2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+4 := ⟨d-4, by omega⟩
  obtain ⟨B, hB, hu⟩ := exists_srwGreenInf_le k
  obtain ⟨b, hb, hl⟩ := green_lower_graph (d := k+4) (by omega)
  refine ⟨b / ((k+4 : ℕ) : ℝ)^(k+2), B, by positivity, hB, fun x y ↦ ?_⟩
  rw [green_real (by omega), show k + 4 - 2 = k + 2 by omega]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hl (x-y))
    rw [div_div]
    have hxy : 1 + (graphNorm (x-y) : ℝ) ≤ ((k+4 : ℕ) : ℝ) * (1 + dist x y) := by
      have h := graph_le_max x y
      push_cast at *
      linarith
    rw [← mul_pow,show k + 4 - 2 = k + 2 by omega]
    gcongr
  · exact ENNReal.ofReal_le_ofReal ((hu _).trans (by
      have hxy := dist_le_graphNorm x y
      gcongr))

theorem green_convolution (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      (∑' z, srwGreen x z * srwGreen z y) =
        (∑' n : ℕ, ((n : ℝ≥0∞) + 1) * srwMass n x y) ∧
      (∑' z, srwGreen x z * srwGreen z y) ≤ ENNReal.ofReal (C / (1 + dist x y)^(d-4)) ∧
      (∑' z, srwGreen x z ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+5 := ⟨d-5, by omega⟩
  obtain ⟨C, hC, h⟩ := green_pair_bound k
  refine ⟨C, hC, fun x y ↦ ⟨Ord.greenPair_eq_time x y, (h x y).trans ?_, ?_⟩⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [show k + 5 - 4 = k+1 by omega]
    have hxy := dist_le_graphNorm x y
    gcongr
  · calc
      _ = ∑' z, srwGreen x z * srwGreen z x := tsum_congr fun z ↦ by
        rw [sq, green_symm z x]
      _ ≤ _ := (h x x).trans (ENNReal.ofReal_le_ofReal (div_le_self hC.le
        (one_le_pow₀ (by simp))))

end BRW.Merged
