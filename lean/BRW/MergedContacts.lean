module

public import BRW.SimplifiedContacts
import all BRW.SimplifiedContacts

@[expose] public section

/-! The real-parameter block tail from Dec23, Lemma 8.1. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified
open private measurable_atDepth from BRW.SimplifiedContacts
variable {d : ℕ}

theorem measurable_contacts (n : ℕ) :
    Measurable (blockContactCount (d := d) n) := by
  unfold blockContactCount
  exact Measurable.tsum fun _ ↦ .tsum fun _ ↦ .tsum fun _ ↦ .tsum fun _ ↦
    measurable_atDepth _ _ _ _

theorem contacts_in_block_tail [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ, 1 ≤ t →
      spatialLaw p d {ω | ENNReal.ofReal (t^2 * (N:ℝ)^2) <
        ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤ ENNReal.ofReal (C/t) := by
  obtain ⟨D,hfin,hD⟩ := contacts_in_block_nat hd p
  refine ⟨2*(D.toReal+1),by positivity,fun N hN t ht ↦ ?_⟩
  let A := ⌊t⌋₊
  have hA : 1 ≤ A := (Nat.le_floor_iff (by linarith)).mpr (by simpa using ht)
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hap : 0 < (A : ℝ) := by linarith
  have hat : (A : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hta : t ≤ 2 * (A : ℝ) := by
    have hu : t < (A : ℝ)+1 := Nat.lt_floor_add_one t
    linarith
  refine le_trans (measure_mono ?_) ((hD A hA N hN).trans ?_)
  · intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    refine lt_of_le_of_lt ?_ hw
    have he : (↑(A*A) : ℝ≥0∞) * (N : ℝ≥0∞)^2 =
        ENNReal.ofReal ((A:ℝ)^2 * (N:ℝ)^2) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity)]
      simp [pow_two]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hap.le hat 2) (sq_nonneg _))
  · have he : D / (A : ℝ≥0∞) = ENNReal.ofReal (D.toReal / A) := by
      rw [ENNReal.ofReal_div_of_pos hap, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast]
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hap (by linarith : 0 < t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hta (show 0 ≤ D.toReal from ENNReal.toReal_nonneg)]

end BRW.Merged
