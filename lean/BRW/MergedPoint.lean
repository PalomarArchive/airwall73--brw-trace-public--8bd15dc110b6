module

public import BRW.OrdinaryPoint
import all BRW.OrdinaryPoint

@[expose] public section

/-! Dec23 Lemma 6.1, including the second-moment estimate with
a common finite constant, and both hitting bounds, on the diagonal too. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Merged
open Ord
open private second_bound from BRW.OrdinaryPoint

theorem point_visits {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 4 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Site d,
      (∫⁻ t, (visits x y t)^2 ∂law p d) ≤ ENNReal.ofReal C * srwGreen x y ∧
      ENNReal.ofReal c * srwGreen x y ≤ law p d {t | 0 < visits x y t} ∧
      law p d {t | 0 < visits x y t} ≤ srwGreen x y := by
  obtain ⟨M,hM,hfin,hb⟩ := second_bound p hd
  obtain ⟨c,hc,h⟩ := point_hit p hd
  refine ⟨c,M.toReal,hc,ENNReal.toReal_pos hM hfin,fun x y ↦ ⟨?_,h x y⟩⟩
  rw [ENNReal.ofReal_toReal hfin]
  exact hb x y

end BRW.Merged
