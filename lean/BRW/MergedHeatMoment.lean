module

public import BRW.MergedHeatStep

@[expose] public section

/-! Coordinate exponential moments propagated along the walk. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

theorem tilt_walk (n : ℕ) (i : Fin d) (t : ℝ) (x : Site d) :
    (∑' y, srwMass n x y * tilt i t x y) ≤ ENNReal.ofReal (Real.exp (n*(t^2/2))) := by
  induction n with
  | zero => simp [srwMass,tilt,ite_mul]
  | succ n ih =>
    simp only [srwMass,← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    calc
      _ ≤ ∑' z, srwMass n x z * tilt i t x z * ENNReal.ofReal (Real.exp (t^2/2)) := by
        apply ENNReal.tsum_le_tsum
        intro z
        refine le_trans ?_ (mul_le_mul_right (tilt_step i t z) (srwMass n x z * tilt i t x z))
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro y
        rw [tilt_add i t x z y]
        exact le_of_eq (by ac_rfl)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right,Nat.cast_succ,add_mul,one_mul,Real.exp_add,
          ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left ih _

theorem tilt_event (x y : Site d) {r t : ℝ} (hr : r ≤ dist x y) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (t*r)) ≤ ∑ i, (tilt i t x y + tilt i (-t) x y) := by
  obtain ⟨i,hi⟩ : ∃ i, r ≤ dist (y i) (x i) := by
    rcases le_or_gt r 0 with h|h
    · exact ⟨0,h.trans dist_nonneg⟩
    by_contra! hn
    exact hr.not_gt ((dist_comm _ _).trans_lt ((dist_pi_lt_iff h).mpr hn))
  rw [Int.dist_eq',Int.cast_abs,Int.cast_sub] at hi
  refine le_trans ?_ (single_le_sum (f := fun i ↦ tilt i t x y + tilt i (-t) x y)
    (fun _ _ ↦ bot_le) (mem_univ i))
  rcases le_abs.mp hi with h|h
  · exact le_add_right (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)))
  · apply le_add_left
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left h ht

end BRW.Merged.Heat
