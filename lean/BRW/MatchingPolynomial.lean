module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Empty-event weights for a matching of opposite terminals.
Deleting one terminal leaves either an unused terminal or one prescribed pair.
The deletion recurrences in the two coordinates give a positive lower bound
when each side has at most `1 / (4*q)` terminals. -/

namespace BRW.Shearer

/-- Alternating matching polynomial of the complete bipartite graph, evaluated at `q`. -/
def F (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | a + 1, b => F q a b - (b : ℝ) * q * F q a (b - 1)

@[simp] theorem F_zero_left (q : ℝ) (b : ℕ) : F q 0 b = 1 := rfl

theorem F_succ_left (q : ℝ) (a b : ℕ) :
    F q (a + 1) b = F q a b - (b : ℝ) * q * F q a (b - 1) := rfl

@[simp] theorem F_zero_right (q : ℝ) (a : ℕ) : F q a 0 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [F_succ_left, ih]

theorem F_succ_right (q : ℝ) (a b : ℕ) :
    F q a (b + 1) = F q a b - (a : ℝ) * q * F q (a - 1) b := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [F_succ_left q a (b + 1), ih b, F_succ_left q a b]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    cases a with
    | zero => simp; ring
    | succ a =>
      cases b with
      | zero => simp; ring
      | succ b =>
        have hx := F_succ_left q a (b + 1)
        have hy := ih b
        simp only [Nat.succ_sub_one, Nat.cast_succ] at hx hy ⊢
        linear_combination ((a : ℝ) + 1) * q * hx - ((b : ℝ) + 1) * q * hy

private theorem deletion_bound {x y c : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2 * x)
    (hc : 0 ≤ c) (hsmall : 4 * c ≤ 1) :
    0 ≤ x - c * y ∧ x ≤ 2 * (x - c * y) := by
  have h₁ := mul_le_mul_of_nonneg_left hy hc
  have h₂ := mul_le_mul_of_nonneg_right hsmall hx
  constructor <;> nlinarith only [h₁, h₂, hx]

private theorem F_bounds (q : ℝ) (a b : ℕ) (hq : 0 ≤ q)
    (ha : 4 * (a : ℝ) * q ≤ 1) (hb : 4 * (b : ℝ) * q ≤ 1) :
    0 ≤ F q a b ∧ F q (a - 1) b ≤ 2 * F q a b ∧ F q a (b - 1) ≤ 2 * F q a b := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      have ha' : 4 * (a : ℝ) * q ≤ 1 := by rw [Nat.cast_succ] at ha; nlinarith
      have hb' : 4 * (b : ℝ) * q ≤ 1 := by rw [Nat.cast_succ] at hb; nlinarith
      have hrow := F_bounds q a (b + 1) hq ha' hb
      have hcol := F_bounds q (a + 1) b hq ha hb'
      have hl := deletion_bound hrow.1 hrow.2.2
        (mul_nonneg (Nat.cast_nonneg (b + 1)) hq) (by linarith only [hb] : 4 * (((b + 1 : ℕ) : ℝ) * q) ≤ 1)
      have hr := deletion_bound hcol.1 hcol.2.1
        (mul_nonneg (Nat.cast_nonneg (a + 1)) hq) (by linarith only [ha] : 4 * (((a + 1 : ℕ) : ℝ) * q) ≤ 1)
      rw [← F_succ_left] at hl
      rw [← F_succ_right] at hr
      exact ⟨hl.1, hl.2, hr.2⟩
termination_by a + b

theorem F_nonneg (q : ℝ) (a b : ℕ) (hq : 0 ≤ q)
    (h : 4 * ((a : ℝ) + (b : ℝ)) * q ≤ 1) : 0 ≤ F q a b := by
  exact (F_bounds q a b hq
    (by nlinarith only [h, mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hq])
    (by nlinarith only [h, mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hq])).1

end BRW.Shearer
