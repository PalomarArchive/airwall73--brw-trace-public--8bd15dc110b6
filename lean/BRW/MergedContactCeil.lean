module

public import BRW.MergedContactBlock

@[expose] public section

/-! The literal cutoff ⌈λ N⌉ and both terms in the final probability
estimate of Lemma 8.1. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged.Contact
open Simplified
variable {d : ℕ} [NeZero d]

theorem ceil_control {N : ℕ} (hN : 1 ≤ N) {t C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) :
    let L := ⌈t*N⌉₊
    1 ≤ L ∧ C*N/L + C*N*((N:ℝ)+L)/(t^2*N^2) ≤ 4*C/t := by
  intro L
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  have ht' : 0 < t := by linarith
  have hl : t*N ≤ (L:ℝ) := Nat.le_ceil _
  have hu : (L:ℝ) < t*N+1 := Nat.ceil_lt_add_one (by positivity)
  have hl' : 1 ≤ (L:ℝ) := by nlinarith
  refine ⟨by exact_mod_cast hl',?_⟩
  have he : (N:ℝ)+L ≤ 3*(t*N) := by nlinarith
  calc
    _ ≤ C*N/(t*N) + C*N*(3*(t*N))/(t^2*N^2) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
    _ = _ := by field_simp; ring

theorem real_block_tail (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 1 ≤ t →
      spatialLaw p d {ω | ENNReal.ofReal (t^2 * (N:ℝ)^2) <
        ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤ ENNReal.ofReal (C/t) := by
  obtain ⟨C,hC,h⟩ := block_tail hd p
  refine ⟨4*C.toReal+1,by positivity,fun N hN t ht ↦ ?_⟩
  let L := ⌈t*N⌉₊
  obtain ⟨hL,hb⟩ := ceil_control hN ht (C := C.toReal) ENNReal.toReal_nonneg
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : 0 < t := by linarith
  refine (h N L hN hL _ (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_lt_top).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (hb.trans (div_le_div_of_nonneg_right (by linarith) ht'.le)))
  change _ ≤ ENNReal.ofReal (C.toReal*N/L + C.toReal*N*((N:ℝ)+L)/(t^2*N^2))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos hl,ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C.toReal * N),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC.ne,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_natCast,le_refl]

end BRW.Merged.Contact
