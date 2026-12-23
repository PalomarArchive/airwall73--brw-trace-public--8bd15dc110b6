module

public import BRW.MergedScheduleEvent
public import BRW.MergedHeatOne

@[expose] public section

/-! The typical schedule contribution to the walk kernel. -/

noncomputable section
open LatticeProb Finset
open scoped Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem schedule_kernel (n : ℕ) (x : Site d) :
    srwHeat d n x = (∑ c : Fin n → Fin d, ∏ i, S1 (cnt c i) (x i)) / (d:ℝ)^n :=
  srwHeat_eq_sched (NeZero.pos d) n x

theorem schedule_lower :
    ∃ a : ℝ, 0 < a ∧ ∃ L : ℕ, ∀ n : ℕ, L ≤ n → ∀ x : Site d,
      dist x 0 ≤ Real.sqrt n → ∀ c ∈ corrected x n,
        a * (n : ℝ)^(-((d : ℝ)/2)) ≤ KS (cnt c) x := by
  obtain ⟨a,ha,N,h⟩ := one_lower d
  refine ⟨a^d,by positivity,2*d*(N+1),fun n hn x hx c hc ↦ ?_⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp hc
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [← sqrt_power,← div_eq_mul_inv,← div_pow,KS]
  have he : (a / Real.sqrt n)^d = ∏ _i : Fin d, a / Real.sqrt n := by simp [div_pow]
  rw [he]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hcnt : (n:ℝ) ≤ 2*d*(cnt c i : ℝ) := by
    rw [mul_comm (2*(d:ℝ))]
    exact (div_le_iff₀ (by positivity)).mp ((mem_filter.mp ht).2 i)
  have hm : N+1 ≤ cnt c i := by
    exact Nat.le_of_mul_le_mul_left (hn.trans (by exact_mod_cast hcnt))
      (Nat.mul_pos (by decide) (NeZero.pos d))
  have hx' : (x i:ℝ)^2 ≤ n := by
    have hi := (dist_le_pi_dist x 0 i).trans hx
    rw [Int.dist_eq',Pi.zero_apply,sub_zero,Int.cast_abs] at hi
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq (Real.sq_sqrt (by positivity))
  refine le_trans ?_ (h (cnt c i) (by omega) (x i) (hx'.trans hcnt) (hp i))
  have hpos : 0 < (cnt c i:ℝ) := by exact_mod_cast (show 0 < cnt c i by omega)
  exact div_le_div_of_nonneg_left ha.le (by positivity) (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (cnt_le c i)))

end BRW.Merged.Heat
