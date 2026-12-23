module

public import BRW.MergedJoinEstimate

@[expose] public section

/-! The annular average of the actual endpoint costs, normalized by
g_R(0), uniformly in the lower and upper truncations. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified

def annular (p : CriticalOffspring) (R : ℕ) (Φ : TestInput → ℝ≥0∞) :=
  (annulusGreen R (0 : Site 5))⁻¹ * ∑ z ∈ spineAnnulus 5 R, vacantPathIntegral p z Φ

theorem annular_cost (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s < t → ∀ R : ℕ, 4*(1+t) ≤ R →
      annular p R (charge s t) ≤ ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C,hC,h⟩ := endpoint_cost p
  refine ⟨C,hC,fun s t hs hst R hr ↦ ?_⟩
  have hr' : 0 < R := by exact_mod_cast (show 0 < (R : ℝ) by linarith)
  obtain ⟨hp,hf⟩ := annulusGreen_pos_lt_top (by decide : 3 ≤ 5) hr' 0
  let b := ENNReal.ofReal (C / (1+s))
  let g := annulusGreen R (0 : Site 5)
  calc
    _ ≤ g⁻¹ * ∑ z ∈ spineAnnulus 5 R, b * srwGreen 0 z := by
      apply mul_le_mul_right
      refine sum_le_sum fun z hz ↦ h s t hs hst z ?_
      have hn := (mem_sdiff.mp hz).2
      rw [mem_latticeCube_iff_dist_le _ _ (by positivity),not_le,dist_comm] at hn
      exact hr.trans hn.le
    _ = b := by
      rw [← mul_sum, mul_left_comm]
      exact (congrArg (b * ·) (ENNReal.inv_mul_cancel hp.ne' hf.ne)).trans (mul_one _)

end BRW.Merged.Star
