module

public import BRW.MergedContactMean

@[expose] public section

/-! Markov's inequality before choosing the height cutoff or threshold. -/

noncomputable section
open Finset MeasureTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged.Contact
open Simplified
variable {d : ℕ} [NeZero d]

def total (N L : ℕ) (ω : SpatialSample d) :=
  ∑ j : Fin N, below (N+j.val) L ω

theorem total_mean (hd : 6 ≤ d) (p : CriticalOffspring) (N L : ℕ) :
    (∫⁻ ω, total N L ω ∂spatialLaw p d) ≤ 2 * coefficient p d * N * (N+L : ℝ≥0∞) := by
  unfold total
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_below (N+j.val) L]
  calc
    _ ≤ ∑ _j : Fin N, coefficient p d * ((2*(N+L) : ℕ) : ℝ≥0∞) := by
      refine sum_le_sum fun j _ ↦ (below_linear hd p _ _).trans (mul_le_mul_right ?_ _)
      exact_mod_cast (show N+j.val+L+1 ≤ 2*(N+L) by have := j.isLt; omega)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_add]
      ring

theorem total_markov (hd : 6 ≤ d) (p : CriticalOffspring) (N L : ℕ)
    {t : ℝ≥0∞} (ht : 0 < t) (hf : t < ∞) :
    spatialLaw p d {ω | t ≤ total N L ω} ≤ 2 * coefficient p d * N * (N+L : ℝ≥0∞) / t := by
  have hm : Measurable (total (d := d) N L) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_below (N+j.val) L
  exact (meas_ge_le_lintegral_div hm.aemeasurable ht.ne' hf.ne).trans
    (ENNReal.div_le_div_right (total_mean hd p N L) _)

theorem block_tail (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ N L : ℕ, 1 ≤ N → 1 ≤ L → ∀ t : ℝ≥0∞, 0 < t → t < ∞ →
      spatialLaw p d {ω | t < ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤
        C * N / L + C * N * (N+L : ℝ≥0∞) / t := by
  obtain ⟨D,hD,h⟩ := cutoff (d := d) p
  let B := 2*coefficient p d
  have hb : B < ∞ := ENNReal.mul_lt_top (by simp) (coefficient_finite _ _)
  refine ⟨max D B,max_lt hD hb,fun N L hN hL t ht hf ↦ ?_⟩
  have hs : {ω : SpatialSample d | t < ∑ j : Fin N, blockContactCount (N+j.val) ω}
      ⊆ changed d N L ∪ {ω | t ≤ total N L ω} := by
    intro ω hw
    by_cases hc : ω ∈ changed d N L
    · exact Or.inl hc
    right
    have he : ∀ j : Fin N, blockContactCount (N+j.val) ω = below (N+j.val) L ω :=
      fun j ↦ of_not_not fun hn ↦ hc ⟨j,hn⟩
    exact le_trans (le_of_lt hw) (sum_congr rfl fun j _ ↦ he j).le
  refine (measure_mono hs).trans ((measure_union_le _ _).trans
    ((add_le_add (h N L hN hL) (total_markov hd p N L ht hf)).trans ?_))
  exact add_le_add
    (ENNReal.div_le_div_right (mul_le_mul_left (le_max_left D B) _) _)
    (ENNReal.div_le_div_right (mul_le_mul_left (mul_le_mul_left (le_max_right D B) _) _) _)

end BRW.Merged.Contact
