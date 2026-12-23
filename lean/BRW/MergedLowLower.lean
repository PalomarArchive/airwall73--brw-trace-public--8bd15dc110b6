module

public import BRW.MergedLowBudget
public import BRW.MergedParityTimes

@[expose] public section

/-! A lower bound at diffusive distance, obtained by using the right
parity only in the second half of the generation window. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal

namespace BRW.Merged.Low
variable {d : ℕ} [NeZero d]

theorem lower_window (hd : d ≤ 4) :
    ∃ (c : ℝ) (L : ℕ), 0 < c ∧ 1 ≤ L ∧ ∀ m : ℕ, L ≤ m →
      ∀ x y : Site d, dist x y ≤ Real.sqrt m →
        ENNReal.ofReal (c * Real.sqrt m ^ (4-d) / m) ≤ window (2*m+1) x y := by
  obtain ⟨c,hc,N,h⟩ := Heat.schedule_heat (d := d)
  refine ⟨c/(4*2^d),max N 4,by positivity,by omega,fun m hm x y hxy ↦ ?_⟩
  have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
  have hm0 : 0 < (m:ℝ) := by linarith
  obtain ⟨I,hI,hi⟩ := Heat.admissible hm' (graphNorm (x-y))
  calc
    _ = ENNReal.ofReal (m/4 * (c / (2*Real.sqrt m)^d)) := by
      rw [← weight_identity hd _ _ hm0,mul_pow]
      congr 1
      field_simp
    _ ≤ ∑ _n ∈ I, ENNReal.ofReal (c / (2*Real.sqrt m)^d) := by
      rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hI (by positivity))
    _ ≤ ∑ n ∈ I, srwMass n x y := by
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hl,hu,hp⟩ := hi n hn
      have hn' : m ≤ n := by exact_mod_cast hl
      have hrn := Real.sqrt_le_sqrt hl
      have hn2 : Real.sqrt n ≤ 2*Real.sqrt m := by
        rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hm0.le]
        exact ⟨by positivity,by linarith⟩
      refine le_trans ?_ (h n (by omega) x y (hxy.trans hrn) hp)
      rw [← Heat.sqrt_power,← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hc.le
        (pow_pos ((Real.sqrt_pos.mpr hm0).trans_le hrn) _) (pow_le_pow_left₀ (by positivity) hn2 _))
    _ ≤ _ := by
      refine sum_le_sum_of_subset fun n hn ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact_mod_cast (hi n hn).2.1

end BRW.Merged.Low
