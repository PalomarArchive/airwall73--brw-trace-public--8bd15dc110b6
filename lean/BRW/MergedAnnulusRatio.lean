module

public import BRW.MergedAnnulusMass
public import BRW.MergedGreenTimeLower

@[expose] public section

/-! Quadratic mass and convergence of the annulus ratio by translation,
using the lower bound obtained by combining one-dimensional kernels. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical Topology ENNReal

namespace BRW.Merged.Boundary
open Simplified Simplified.Local
variable {d : ℕ} [NeZero d]

theorem annulus_card (R : ℕ) : (R:ℝ)^d ≤ (spineAnnulus d R).card := by
  have hsub : latticeCube (0 : Site d) (R:ℝ) ⊆ latticeCube 0 (2*R) :=
    cube_subset (by positivity) (by linarith [show (0:ℝ) ≤ R by positivity])
  rw [spineAnnulus,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
    show 2*(R:ℝ) = ↑(2*R:ℕ) by push_cast; rfl,cube_card,cube_card,le_sub_iff_add_le]
  push_cast
  refine (pow_add_pow_le (by positivity) (by positivity) (NeZero.ne d)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [show (0:ℝ) ≤ R by positivity]) d

theorem quadratic (hd : 5 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R →
    c * (R:ℝ)^2 ≤ (annulusGreen R (0 : Site d)).toReal := by
  obtain ⟨c,hc,h⟩ := Heat.green_from_times (d := d) (by omega)
  refine ⟨c/3^(d-2),by positivity,fun R hr ↦ ?_⟩
  have hp : (0:ℝ) < R := by exact_mod_cast hr
  rw [annulusGreen,ENNReal.toReal_sum (fun z _ ↦ Capacity.g_finite hd 0 z)]
  calc
    _ = (R:ℝ)^d * (c/(3*R)^(d-2)) := by
      rw [mul_pow]
      nth_rw 1 [show (R:ℝ)^d = (R:ℝ)^(d-2)*(R:ℝ)^2 by rw [← pow_add]; congr 1; omega]
      field_simp
    _ ≤ ∑ _z ∈ spineAnnulus d R, c/(3*R)^(d-2) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (annulus_card R) (by positivity)
    _ ≤ _ := by
      refine sum_le_sum fun z hz ↦ ?_
      have hl := ENNReal.toReal_mono (Capacity.g_finite hd 0 z) (h 0 z)
      rw [ENNReal.toReal_ofReal (by positivity)] at hl
      refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) ?_ _)) hl
      linarith [(mem_annulus R z).mp hz |>.2,show (1 : ℝ) ≤ R by exact_mod_cast hr]

theorem ratio (hd : 5 ≤ d) (x : Site d) :
    Tendsto (fun R : ℕ ↦ (annulusGreen R x).toReal / (annulusGreen R (0 : Site d)).toReal)
      atTop (𝓝 1) := by
  obtain ⟨c,hc,hlo⟩ := quadratic (d := d) hd
  obtain ⟨B, hB, hb⟩ := linear_error hd x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (B/(ε*c))
  filter_upwards [hb, eventually_ge_atTop (N+1)] with R hr hR
  have hpos : 0 < R := by omega
  have hpos' : (0:ℝ) < R := by exact_mod_cast hpos
  have hNR : (N:ℝ) ≤ R := by exact_mod_cast (show N ≤ R by omega)
  have hden := hlo R hpos
  have hg : 0 < (annulusGreen R (0 : Site d)).toReal := lt_of_lt_of_le (by positivity) hden
  have hB' : B < (R:ℝ)*(ε*c) := (div_lt_iff₀ (mul_pos hε hc)).mp (hN.trans_le hNR)
  rw [Real.dist_eq, div_sub_one hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg]
  calc
    _ ≤ B*(R:ℝ) := hr
    _ < ((R:ℝ)*(ε*c)) * (R:ℝ) := mul_lt_mul_of_pos_right hB' hpos'
    _ = ε*(c*(R:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hε.le

end BRW.Merged.Boundary
