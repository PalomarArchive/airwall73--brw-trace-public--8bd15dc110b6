module

public import BRW.MergedContactKernel
public import BRW.MergedContactCutoff
public import BRW.MergedDisplacementLaw
import all BRW.SimplifiedContacts

@[expose] public section

/-! The full chain of bounds at lines 1903–1916, with the extra
one in the cubic denominator and no far-side cutoff. -/

noncomputable section
open Finset MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged.Contact
open Simplified
open BRW.Simplified (truncated depthFactor heatFactor)
open private mean_atDepth measurable_atDepth from BRW.SimplifiedContacts
open BRW (generationBound heatConstant cubic)
variable {d : ℕ}

theorem below_eq (n L : ℕ) (ω : SpatialSample d) :
    below n L ω = ∑' a : Fin (n+1), ∑' j : Fin (L+1), ∑' b : ℕ, ∑' k : ℕ,
      Scale.pairsAt (n-a.val) (n+1+b) j.val k ω := by
  simp only [below,truncated,ENNReal.tsum_prod',Scale.pairsAt]

def coefficient (p : CriticalOffspring) (d : ℕ) := 8 * depthFactor p d

theorem coefficient_finite (p : CriticalOffspring) (d : ℕ) : coefficient p d < ∞ := by
  have hg : generationBound p ≠ ∞ := by simp [generationBound,p.variance_lt_top.ne]
  have hh : heatFactor d ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top hh.lt_top (ENNReal.mul_lt_top hg.lt_top hg.lt_top))

private theorem cubic_shift (x m : ℕ) (hm : 1 ≤ m) :
    cubic (x+m) ≤ 8 * weight x m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 < (x:ℝ)+m := by linarith [Nat.cast_nonneg (α := ℝ) x]
  have he : cubic (x+m) = ENNReal.ofReal (1 / ((x:ℝ)+m)^3) := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [cubic]
  rw [he,weight,← ENNReal.ofReal_ofNat (n := 8),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht : (x:ℝ)+1+m ≤ 2*(x+m) := by linarith [Nat.cast_nonneg (α := ℝ) x]
  exact (pow_le_pow_left₀ (by positivity) ht 3).trans_eq (by ring)

variable [NeZero d]

theorem below_mean (hd : 6 ≤ d) (p : CriticalOffspring) (n L : ℕ) :
    (∫⁻ ω, below n L ω ∂spatialLaw p d) ≤ coefficient p d * majorant n L := by
  unfold below truncated
  rw [lintegral_tsum (fun _ ↦ (measurable_atDepth _ _ _ _).aemeasurable)]
  simp only [majorant,← ENNReal.tsum_mul_left,ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun a ↦ ENNReal.tsum_le_tsum fun j ↦
    ENNReal.tsum_le_tsum fun b ↦ ENNReal.tsum_le_tsum fun k ↦ ?_
  have ha := a.isLt
  refine (mean_atDepth hd p (show n-a.val < n+1+b by omega) j.val k).trans ?_
  rw [show j.val + (n+1+b-(n-a.val)) + k = (a.val+j.val) + (b+1+k) by omega]
  refine (mul_le_mul_right (cubic_shift _ _ (by omega)) _).trans_eq ?_
  unfold coefficient
  ac_rfl

theorem below_linear (hd : 6 ≤ d) (p : CriticalOffspring) (n L : ℕ) :
    (∫⁻ ω, below n L ω ∂spatialLaw p d) ≤ coefficient p d * ((n+L+1 : ℕ) : ℝ≥0∞) :=
  (below_mean hd p n L).trans (mul_le_mul_right (sum_linear n L) _)

end BRW.Merged.Contact
