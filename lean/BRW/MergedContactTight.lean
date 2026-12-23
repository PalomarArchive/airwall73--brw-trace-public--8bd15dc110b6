module

public import BRW.MergedContactCeil

@[expose] public section

/-! Uniform tightness deduced from the height-cutoff bound for real λ. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Contact
open Simplified

theorem tight {d : ℕ} [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      spatialLaw p d {ω | (K:ℝ≥0∞) * (N:ℝ≥0∞)^2 <
        ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤ ε := by
  obtain ⟨C,hC,h⟩ := real_block_tail hd p
  intro ε hε
  obtain ⟨A,hA,hb⟩ := ENNReal.exists_nat_pos_mul_gt hε.ne'
    (ENNReal.ofReal_ne_top (r := C))
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  have ha' : (0:ℝ) < A := by linarith
  refine ⟨A^2,by positivity,fun N hN ↦ ?_⟩
  have ht := h N hN A ha
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_div_of_pos ha',
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at ht
  rw [Nat.cast_pow]
  refine ht.trans ((ENNReal.div_le_iff (by positivity) (ENNReal.natCast_ne_top _)).mpr ?_)
  exact hb.le.trans_eq (mul_comm _ _)

end BRW.Merged.Contact
