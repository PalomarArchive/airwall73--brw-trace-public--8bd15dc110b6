module

public import BRW.MergedLowHit
public import BRW.MergedLowLower

@[expose] public section

/-! Uniform ordinary-tree hitting estimate for d ≤ 4. The radius is
the square root of the time parameter. The harmonic loss at d = 4 is
retained in all four dimensions. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Merged.Low
open BRW.Ord

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

theorem diffusive_hit (hd : d ≤ 4) :
    ∃ (c : ℝ) (L : ℕ), 0 < c ∧ 1 ≤ L ∧ ∀ m : ℕ, L ≤ m →
      ∀ x y : Site d, dist x y ≤ Real.sqrt m →
        ENNReal.ofReal (c / (m * H (2*m+1))) ≤ law p d {t | 0 < visits x y t} := by
  obtain ⟨b,B,hB,hb,hu⟩ := uniform_budget (d := d) hd
  obtain ⟨c,L,hc,hL,hl⟩ := lower_window (d := d) hd
  let A := (factor p).toReal
  have hf : factor p ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,p.variance_lt_top.ne⟩) (by simp)
  have hA : 0 < A := ENNReal.toReal_pos (by unfold factor; positivity) hf
  refine ⟨c/(A*B),L,by positivity,hL,fun m hm x y hxy ↦ ?_⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : 0 < H (2*m+1) := H_pos (by omega)
  let W := B * Real.sqrt m ^ (4-d) * H (2*m+1)
  have hw : 0 < W := by unfold W; positivity
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (mul_pos hA hw)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity),show c/(A*B)/(m * H (2*m+1)) * (A*W) =
    c * Real.sqrt m ^ (4-d) / m by unfold W; field_simp]
  refine (hl m hm x y hxy).trans ((window_hit p hb _ x y).trans ?_)
  rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_toReal hf]
  exact mul_le_mul_right (mul_le_mul_right (hu m (by omega)) _) _

end BRW.Merged.Low
