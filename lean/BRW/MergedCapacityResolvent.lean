module

public import BRW.MergedCapacityDomination

@[expose] public section

/-! Resolvent identity for the ordinary walk, first for nonnegative
potentials, then for the signed charge of the hitting probability. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d]

theorem by_generation (H : Site d → ℝ≥0∞) (z : Site d) :
    potentialE H z = ∑' n, ∑' x, srwMass n z x * H x := by
  unfold potentialE srwGreen
  simp_rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

theorem resolvent (H : Site d → ℝ≥0∞) (z : Site d) :
    potentialE H z = H z + potentialE (one H) z := by
  rw [by_generation,tsum_eq_zero_add' ENNReal.summable,by_generation]
  congr 1
  · simp [srwMass,ite_mul]
  refine tsum_congr fun n ↦ ?_
  simp only [srwMass,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [one,← ENNReal.tsum_mul_left,mul_assoc]

theorem to_real (hd : 5 ≤ d) {H : Site d → ℝ≥0∞} (hH : ∀ x, H x ≠ ∞)
    {z : Site d} (hf : potentialE H z ≠ ∞) :
    Summable (fun x ↦ g z x * (H x).toReal) ∧
    (potentialE H z).toReal = ∑' x, g z x * (H x).toReal := by
  unfold potentialE at *
  have h := ENNReal.summable_toReal hf
  rw [ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (g_finite hd z x) (hH x))]
  simpa only [g,ENNReal.toReal_mul,and_true] using h

variable (Q : Finset (Site d)) (p : CriticalOffspring)

def charge (x : Site d) := hit Q p x - avg Q p x

theorem representation (hd : 5 ≤ d) (z : Site d) :
    (∑' x, g z x * charge Q p x) = hit Q p z := by
  have hf := potential_finite Q p hd z
  have he := resolvent (hitE Q p) z
  have ho := (ENNReal.add_ne_top.mp (he ▸ hf : hitE Q p z + potentialE (one (hitE Q p)) z ≠ ∞)).2
  obtain ⟨sh,eh⟩ := to_real hd (hit_finite Q p) hf
  obtain ⟨so,eo⟩ := to_real hd (fun x ↦ ((one_le Q p x).trans_lt
    (ENNReal.sum_lt_top.mpr fun y _ ↦ lt_top_iff_ne_top.mpr (g_finite hd x y))).ne) ho
  simp only [charge,hit,avg,mul_sub]
  rw [sh.tsum_sub so,← eh,← eo,he,ENNReal.toReal_add (hit_finite Q p z) ho,add_sub_cancel_right]

end BRW.Merged.Capacity
