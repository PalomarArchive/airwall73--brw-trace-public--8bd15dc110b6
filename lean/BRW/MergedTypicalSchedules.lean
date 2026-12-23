module

public import BRW.MergedScheduleTail

@[expose] public section

/-! The prefix count bound needed for the parity correction. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem typical_half :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      (d : ℝ)^r / 2 ≤ (typical d (r+d) r).card := by
  obtain ⟨N,hN⟩ := exists_nat_gt (10*(d:ℝ)*(2*d*Real.exp (3/5)))
  refine ⟨N,fun r hr ↦ ?_⟩
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hr' : (N : ℝ) ≤ ((r+d:ℕ):ℝ) := by exact_mod_cast (hr.trans (Nat.le_add_right _ _))
  let t := ((r+d:ℕ):ℝ)/(10*d)
  have h : 2*d*Real.exp (3/5) ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).trans_le (hN.le.trans hr')
  have hb : (d : ℝ) * Real.exp (3/5) * Real.exp (-t) ≤ 1/2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  have he := schedule_tail (d := d) (r+d) r le_rfl
  rw [neg_div] at he
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^r)).mp (he.trans hb)
  rw [Finset.card_sdiff_of_subset (subset_univ _), Nat.cast_sub
    (card_le_card (subset_univ _)),card_sched] at hu
  linarith

end BRW.Merged.Heat
