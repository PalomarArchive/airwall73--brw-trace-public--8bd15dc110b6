module

public import BRW.MergedScheduleProduct

@[expose] public section

/-! Parity-qualified lower bound by conditioning on the coordinate choices. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem schedule_heat :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y : Site d,
      dist x y ≤ Real.sqrt n → (graphNorm (x-y) : ZMod 2) = (n : ZMod 2) →
        ENNReal.ofReal (c * (n : ℝ)^(-((d : ℝ)/2))) ≤ srwMass n x y := by
  obtain ⟨a,ha,L,hl⟩ := schedule_lower (d := d)
  obtain ⟨N,hN⟩ := corrected_probability (d := d)
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨1/(2*(d:ℝ)^d)*a,by positivity,max N L,fun n hn x y hx hp ↦ ?_⟩
  rw [← dist_sub_right x y y,sub_self] at hx
  rw [srwMass_eq_srwHeat,srwHeat_eq_sched (NeZero.pos d)]
  apply ENNReal.ofReal_le_ofReal
  let t := (n : ℝ)^(-((d : ℝ)/2))
  let B := corrected (x-y) n
  have hb := hN n (by omega) _ hp
  calc
    _ = 1/(2*(d:ℝ)^d) * (a*t) := mul_assoc _ _ _
    _ ≤ (B.card : ℝ)/(d:ℝ)^n * (a*t) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (∑ _c ∈ B, a*t) / (d:ℝ)^n := by
      rw [sum_const,nsmul_eq_mul,div_mul_eq_mul_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (sum_le_sum (s := B) (hl n (by omega) (x-y) hx)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ KS_nonneg _ _)

end BRW.Merged.Heat
