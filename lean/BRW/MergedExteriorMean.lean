module

public import BRW.MergedCapacity
public import BRW.MergedHeatStep
import all BRW.OrdinaryPoint

@[expose] public section

/-! Real walk averages and the discrete Green equation, for the uniform
finite-set estimate recalled in Dec23 §5.2. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
open private green_split from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
def P (f : Site d → ℝ) (x : Site d) :=
  (∑ i : Fin d, (f (x+unit i) + f (x-unit i))) / (2*d)

omit [NeZero d] in
theorem P_sub (f v : Site d → ℝ) (x : Site d) :
    P (fun y ↦ f y - v y) x = P f x - P v x := by
  simp only [P,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

omit [NeZero d] in
theorem P_smul (a : ℝ) (f : Site d → ℝ) (x : Site d) :
    P (fun y ↦ a * f y) x = a * P f x := by
  simp [P,← mul_add,← mul_sum,mul_div_assoc]

omit [NeZero d] in
theorem P_mono (f v : Site d → ℝ) (h : ∀ x, f x ≤ v x) (x : Site d) : P f x ≤ P v x := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ add_le_add (h _) (h _)) (by positivity)

theorem P_real (f : Site d → ℝ≥0∞) (hf : ∀ x, f x ≠ ∞) (x : Site d) :
    P (fun y ↦ (f y).toReal) x = (one f x).toReal := by
  rw [one,Heat.step_average,ENNReal.toReal_div,ENNReal.toReal_sum (fun _ _ ↦ hf _)]
  simp only [P, Fintype.sum_prod_type,Fintype.sum_bool,dirVec_eq_unit,dirVec_eq_neg_unit,
    sub_eq_add_neg,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]

theorem P_hit (Q : Finset (Site d)) (p : CriticalOffspring) (x : Site d) :
    P (hit Q p) x = avg Q p x := P_real (hitE Q p) (hit_finite Q p) x

theorem P_green (hd : 5 ≤ d) (x y : Site d) :
    g x y - P (fun t ↦ g t y) x = if x = y then 1 else 0 := by
  have h : srwGreen x y =
      (if x = y then 1 else 0) + one (fun t ↦ srwGreen t y) x := green_split x y
  have he := ENNReal.add_ne_top.mp ((congrArg (· ≠ ∞) h).mp (g_finite hd x y))
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add he.1 he.2] at hh
  unfold g
  rw [P_real _ (fun t ↦ g_finite hd t y),hh,add_sub_cancel_right]
  split <;> simp

theorem P_green' (hd : 5 ≤ d) (x z : Site d) :
    g z x - P (g z) x = if x = z then 1 else 0 := by
  rw [g_symm z x,← P_green hd]
  exact congrArg (g x z - ·) (congrArg (P · x) (funext fun t ↦ g_symm z t))

end BRW.Merged.Capacity.Exterior
