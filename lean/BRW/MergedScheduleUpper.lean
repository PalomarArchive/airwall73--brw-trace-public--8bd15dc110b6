module

public import BRW.MergedScheduleTail
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRWGreenGrad

@[expose] public section

/-! The supremum bound with the paper's threshold n/(2d). -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem typical_upper {n : ℕ} (hn : 1 ≤ n) (x : Site d) (c : Fin n → Fin d)
    (hc : c ∈ typical d n n) :
    KS (cnt c) x ≤ (Real.sqrt 2 * Real.sqrt (2*d))^d / (Real.sqrt n)^d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← div_pow,KS]
  have he (a : ℝ) : a^d = ∏ _i : Fin d, a := by simp
  rw [he]
  refine prod_le_prod₀ (fun _ _ ↦ S1_nonneg _ _) fun i _ ↦ ?_
  refine (srwHeat_one_le _ _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← Real.sqrt_mul (by positivity : 0 ≤ 2*(d:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have h := (div_le_iff₀ (by positivity : 0 < 2*(d:ℝ))).mp ((mem_filter.mp hc).2 i)
  nlinarith

theorem atypical_upper {n : ℕ} (hn : 1 ≤ n) :
    ((univ \ typical d n n).card : ℝ) / (d:ℝ)^n ≤
      (d:ℝ) * Real.exp (3/5) * (10*d)^d * d.factorial / Real.sqrt n ^ d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine (schedule_tail n n (Nat.le_add_right n d)).trans ?_
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn0.le,by nlinarith⟩
  have he := Real.pow_div_factorial_le_exp (n/(10*d) : ℝ) (by positivity) d
  rw [div_pow] at he
  rw [neg_div,Real.exp_neg]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (by positivity : 0 < Real.sqrt n) d) (pow_le_pow_left₀ (by positivity) hs d))
  have hf : 0 < (d.factorial:ℝ) := by positivity
  field_simp at he ⊢
  exact he

theorem schedule_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x y : Site d,
      srwMass n x y ≤ ENNReal.ofReal (C / Real.sqrt n ^ d) := by
  let A := (Real.sqrt 2 * Real.sqrt (2*d))^d
  let B := (d:ℝ) * Real.exp (3/5) * (10*d)^d * d.factorial
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨A+B,by unfold A B; positivity,fun n hn x y ↦ ?_⟩
  let U := A / Real.sqrt n ^ d
  let T := univ \ typical d n n
  rw [srwMass_eq_srwHeat,srwHeat_eq_sched (NeZero.pos d),add_div]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add_right (atypical_upper (d := d) hn) U)
  rw [← mul_div_cancel_right₀ U (by positivity : (d:ℝ)^n ≠ 0),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ c : Fin n → Fin d, (U + if c ∈ T then 1 else 0) := by
      apply sum_le_sum
      intro c _
      by_cases hc : c ∈ typical d n n
      · rw [ite_eq_right (fun h ↦ (mem_sdiff.mp h).2 hc),add_zero]
        exact typical_upper hn _ c hc
      · rw [ite_eq_left (mem_sdiff.mpr ⟨mem_univ _,hc⟩)]
        refine le_add_of_nonneg_of_le (by dsimp [U,A]; positivity) ?_
        rw [KS]
        exact prod_le_one₀ (fun _ _ ↦ S1_nonneg _ _) (fun _ _ ↦ srwHeat_le_one (by decide : 0 < 1) _ _)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,mul_one,card_sched,mul_comm]

end BRW.Merged.Heat
