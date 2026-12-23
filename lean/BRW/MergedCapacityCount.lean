module

public import BRW.MergedCapacityStep
import all BRW.OrdinaryPoint

@[expose] public section

/-! Successful child trees. Counting ordered pairs pays for every
overcount beyond the first, without a third moment assumption. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Capacity
open BRW.Ord
open BRW.Ord (childSample Branches branches)
open private branches_law lintegral_childSum lintegral_childSum_sq from BRW.OrdinaryPoint

variable {d : ℕ} (Q : Finset (Site d))

def count (x : Site d) (t : Sample d) : ℝ≥0∞ :=
  ∑ j ∈ range (t.1 []), enters Q x (childSample t j)

private theorem success_le_count {x : Site d} (hx : x ∉ Q) (t : Sample d) :
    success Q x t ≤ count Q x t := by
  unfold success
  split
  · rename_i h
    obtain ⟨j,hj,hh⟩ := ((children Q x t).mp h).resolve_left hx
    have he : enters Q x (childSample t j) = 1 := ite_eq_left hh
    rw [← he]
    exact single_le_sum (f := fun i ↦ enters Q x (childSample t i)) (fun _ _ ↦ bot_le) hj
  exact bot_le

private theorem count_nat (x : Site d) (t : Sample d) :
    ∃ n : ℕ, count Q x t = n := by
  let P (j : ℕ) := childSample t j ∈ visitsSet Q (x + dirVec ((childSample t j).2 []))
  refine ⟨((range (t.1 [])).filter P).card,?_⟩
  calc
    _ = ∑ j ∈ (range (t.1 [])).filter P, (1:ℝ≥0∞) := by
      rw [sum_filter]
      rfl
    _ = _ := by simp

private theorem count_bound (x : Site d) (t : Sample d) :
    count Q x t + count Q x t ≤ success Q x t + count Q x t ^ 2 := by
  unfold success
  split
  · obtain ⟨n,h⟩ := count_nat Q x t
    rw [h]
    exact_mod_cast (show n+n ≤ 1+n^2 by nlinarith)
  · rename_i h
    have he : count Q x t = 0 := by
      refine sum_eq_zero fun j hj ↦ ite_eq_right ?_
      exact fun hh ↦ h ((children Q x t).mpr (Or.inr ⟨j,hj,hh⟩))
    simp [he]

variable [NeZero d] (p : CriticalOffspring)

theorem one_le_one (x : Site d) : one (hitE Q p) x ≤ 1 := by
  rw [← enters_mean]
  calc
    _ ≤ ∫⁻ _t, (1:ℝ≥0∞) ∂law p d := lintegral_mono fun t ↦ by
      unfold enters success
      split <;> simp
    _ = _ := by simp

theorem one_finite (x : Site d) : one (hitE Q p) x ≠ ∞ :=
  ((one_le_one Q p x).trans_lt ENNReal.one_lt_top).ne

private theorem count_mean (x : Site d) :
    (∫⁻ t, count Q x t ∂law p d) = one (hitE Q p) x :=
  (lintegral_childSum p _ (measurable_enters Q x)).trans (enters_mean Q p x)

private theorem count_sq (x : Site d) :
    (∫⁻ t, count Q x t ^ 2 ∂law p d) =
      one (hitE Q p) x + p.variance * one (hitE Q p) x ^ 2 := by
  unfold count
  rw [lintegral_childSum_sq p _ (measurable_enters Q x)]
  have he (t : Sample d) : enters Q x t ^ 2 = enters Q x t := by
    unfold enters success
    split <;> simp
  simp_rw [he, enters_mean]

private theorem child_measurable (H : Sample d → ℝ≥0∞) (hH : Measurable H)
    (μ : CriticalOffspring) :
    Measurable (fun t : Sample d ↦ ∑ j ∈ range (t.1 []), H (childSample t j)) := by
  let F (q : Branches d) := ∑ j ∈ range q.1, H (q.2 j)
  have hf : Measurable F := measurable_from_prod_countable_right fun k ↦
    (range k).measurable_sum fun j _ ↦ hH.comp (measurable_pi_apply j)
  exact hf.comp (branches_law μ).measurable

private theorem integral_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {X Y : α → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (h₁ : ∀ t, Y t ≤ X t) (h₂ : ∀ t, X t + X t ≤ Y t + X t ^ 2)
    {a b c : ℝ≥0∞} (ha : a ≠ ∞)
    (ex : (∫⁻ t, X t ∂μ) = a) (ey : (∫⁻ t, Y t ∂μ) = b)
    (es : (∫⁻ t, X t ^ 2 ∂μ) = a + c) : b ≤ a ∧ a ≤ b + c := by
  constructor
  · rw [← ex,← ey]
    exact lintegral_mono h₁
  have h : (∫⁻ t, X t + X t ∂μ) ≤ ∫⁻ t, Y t + X t ^ 2 ∂μ := lintegral_mono h₂
  rw [lintegral_add_left hX,lintegral_add_left hY,ey,ex,es,add_left_comm b] at h
  exact ENNReal.le_of_add_le_add_left ha h

theorem deficit {x : Site d} (hx : x ∉ Q) :
    hitE Q p x ≤ one (hitE Q p) x ∧
      one (hitE Q p) x ≤ hitE Q p x + p.variance * one (hitE Q p) x ^ 2 := by
  have hm : Measurable (count Q x) := child_measurable _ (measurable_enters Q x) p
  exact integral_bound (law p d) hm (measurable_success Q x)
    (success_le_count Q hx) (count_bound Q x) (one_finite Q p x)
    (count_mean Q p x) (hit_mean Q p x) (count_sq Q p x)

end BRW.Merged.Capacity
