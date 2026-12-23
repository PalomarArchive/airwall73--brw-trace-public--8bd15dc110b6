module

public import BRW.MergedHeatMoment

@[expose] public section

/-! The maximum-norm exponential tail bound used at lines 455–457. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Heat
variable {d : ℕ} [NeZero d]

def outside (n : ℕ) (x y : Site d) (r : ℝ) :=
  if r ≤ dist x y then srwMass n x y else 0

theorem tilt_tail (n : ℕ) (x : Site d) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' y, outside n x y r) * ENNReal.ofReal (Real.exp (t*r)) ≤
      ENNReal.ofReal (2*d*Real.exp (n*(t^2/2))) := by
  let E := ENNReal.ofReal (Real.exp (n*(t^2/2)))
  rw [← ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' y, srwMass n x y * ∑ i, (tilt i t x y + tilt i (-t) x y) := by
      apply ENNReal.tsum_le_tsum
      intro y
      unfold outside
      split
      · rename_i h
        exact mul_le_mul_right (tilt_event x y h ht) _
      · simp
    _ = ∑ i, ((∑' y, srwMass n x y * tilt i t x y) +
               (∑' y, srwMass n x y * tilt i (-t) x y)) := by
      have he (y : Site d) : ∑ i, (tilt i t x y + tilt i (-t) x y) =
          ∑' i, (tilt i t x y + tilt i (-t) x y) := (tsum_fintype _).symm
      simp_rw [he,← ENNReal.tsum_mul_left,mul_add]
      rw [ENNReal.tsum_comm,tsum_fintype]
      simp_rw [ENNReal.tsum_add]
    _ ≤ ∑ _i : Fin d, (E + E) := by
      apply sum_le_sum
      intro i _
      exact add_le_add (tilt_walk n i t x) (by simpa only [neg_sq] using tilt_walk n i (-t) x)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← two_mul,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
      simp only [E,ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
      ac_rfl

theorem walk_tail (n : ℕ) (hn : 1 ≤ n) (x : Site d) {r : ℝ} (hr : 0 ≤ r) :
    (∑' y, outside n x y r) ≤ ENNReal.ofReal (2*d*Real.exp (-(r^2)/(2*n))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let t := r / n
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (Real.exp_pos (t*r))).ne'
    ENNReal.ofReal_ne_top).mp
  refine (tilt_tail n x r (t := t) (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc (2*(d:ℝ)),← Real.exp_add]
  congr 3
  unfold t
  field_simp
  ring

end BRW.Merged.Heat
