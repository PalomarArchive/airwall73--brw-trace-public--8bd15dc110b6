module

public import BRW.MergedCapacityResolvent
public import BRW.MergedCapacityCount

@[expose] public section

/-! The total signed mass of the nonlinear defect is well defined.
Off the target the defect is quadratic. On the target only finitely many
values need to be controlled. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d] (Q : Finset (Site d)) (p : CriticalOffspring)

theorem quadratic {x : Site d} (hx : x ∉ Q) :
    |charge Q p x| ≤ p.variance.toReal * avg Q p x ^ 2 := by
  obtain ⟨h₁,h₂⟩ := deficit Q p hx
  have h : hit Q p x ≤ avg Q p x := ENNReal.toReal_mono (one_finite Q p x) h₁
  rw [charge,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,sub_le_iff_le_add',avg,hit]
  have hf : p.variance * one (hitE Q p) x ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top p.variance_lt_top.ne (ENNReal.pow_ne_top (one_finite Q p x))
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hit_finite Q p x,hf⟩) h₂
  rwa [ENNReal.toReal_add (hit_finite Q p x) hf,ENNReal.toReal_mul,ENNReal.toReal_pow] at hb

theorem charge_decay (hd : 5 ≤ d) : Decay (charge Q p) := by
  obtain ⟨C,hC,h⟩ := avg_le Q p hd
  let F (x : Site d) := |charge Q p x| / g 0 x ^ 2
  have hn (x) : 0 ≤ F x := by unfold F; positivity
  have hs : 0 ≤ ∑ y ∈ Q, F y := sum_nonneg fun y _ ↦ hn y
  let B := p.variance.toReal * C^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨(1+B) + ∑ y ∈ Q, F y,by positivity,fun x ↦ ?_⟩
  have hp := g_pos hd 0 x
  by_cases hx : x ∈ Q
  · exact (div_le_iff₀ (pow_pos hp _)).mp ((single_le_sum (f := F) (fun y _ ↦ hn y) hx).trans
      (le_add_of_nonneg_left (by positivity)))
  refine (quadratic Q p hx).trans ?_
  calc
    _ ≤ p.variance.toReal * (C * g 0 x) ^ 2 := by
      have : 0 ≤ avg Q p x := ENNReal.toReal_nonneg
      gcongr
      exact h x
    _ = B * g 0 x ^ 2 := by rw [mul_pow,← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end BRW.Merged.Capacity
