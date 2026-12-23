module

public import BRW.CompletedMatching
public import Mathlib.Data.Nat.Choose.Sum
import all BRW.MatchingPolynomial

@[expose] public section

/-! The alternating sum in §4.2, its strict positivity under either
kind of deletion, and the obstruction from a single terminal with
many possible partners. -/

noncomputable section
open Finset
open scoped Classical
namespace BRW.Merged.Star
open Shearer
open private F_bounds from BRW.MatchingPolynomial

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem alternating (s : Outcome α β) :
    (∑ m : Outcome α β, if m.val ⊆ s.val then (-1:ℝ)^m.val.card else 0) =
      if s.val = ∅ then 1 else 0 := by
  rw [← sum_filter]
  have e : (∑ m ∈ s.val.powerset, (-1:ℝ)^m.card) = if s.val = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := s.val))
  rw [← e]
  refine sum_bij (fun m _ ↦ m.val) (fun _ h ↦ mem_powerset.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ he ↦ Subtype.ext he) ?_ (fun _ _ ↦ rfl)
  intro m hm
  have h := mem_powerset.mp hm
  have h' : (↑m : Set (α × β)) ⊆ s.val := h
  exact ⟨⟨m,s.property.1.mono h',s.property.2.mono h'⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem alternating_eq (q : ℝ) :
    (∑ m : Outcome α β, (-q)^m.val.card) = F q (Fintype.card α) (Fintype.card β) := by
  let A (m s : Outcome α β) :=
    (if m.val ⊆ s.val then (-1:ℝ)^m.val.card else 0) * atom q s.val
  have row (m : Outcome α β) : (∑ s, A m s) = (-q)^m.val.card := by
    rw [neg_pow,← sum_containing q m.val m.property,mul_sum]
    exact sum_congr rfl fun s _ ↦ by unfold A; split <;> simp
  let u : Outcome α β := ⟨∅,empty_isMatching⟩
  calc
    _ = ∑ m, ∑ s, A m s := sum_congr rfl fun m _ ↦ (row m).symm
    _ = ∑ s : Outcome α β, (if s.val = ∅ then 1 else 0) * atom q s.val := by
      rw [sum_comm]
      simp only [A,← sum_mul,alternating]
    _ = _ := by
      rw [sum_eq_single u]
      · simp [u,atom]
      · intro s _ h
        simp [show s.val ≠ ∅ from fun e ↦ h (Subtype.ext e)]
      · simp

theorem positive_deletion (q : ℝ) (a b : ℕ) (hq : 0 ≤ q)
    (h : 4*((a:ℝ)+b)*q ≤ 1) :
    0 < F q a b ∧ F q (a-1) b / 2 ≤ F q a b ∧ F q a (b-1) / 2 ≤ F q a b := by
  have h₁ : 4 * (a : ℝ) * q ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) hq]
  have h₂ : 4 * (b : ℝ) * q ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a) hq]
  have hp (k : ℕ) (hk : k ≤ a) : 0 < F q k b := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hu : 4 * ((k+1 : ℕ) : ℝ) * q ≤ 1 := le_trans (by gcongr) h₁
      have hl := (F_bounds q _ b hq hu h₂).2.1
      rw [Nat.succ_sub_one] at hl
      linarith [ih (Nat.le_of_succ_le hk)]
  have hb := F_bounds q a b hq h₁ h₂
  exact ⟨hp a le_rfl,by linarith [hb.2.1],by linarith [hb.2.2]⟩

theorem partner_bound (w : Outcome α β → ℝ) (hw : ∀ s, 0 ≤ w s) (h₁ : ∑ s, w s = 1)
    (x : α) (q : ℝ) (h : ∀ y : β, (∑ s, if (x,y) ∈ s.val then w s else 0) = q) :
    (Fintype.card β : ℝ) * q ≤ 1 := by
  calc
    _ = ∑ y : β, ∑ s, if (x,y) ∈ s.val then w s else 0 := by simp_rw [h]; simp
    _ ≤ ∑ s, w s := by
      rw [sum_comm]
      refine sum_le_sum fun s _ ↦ ?_
      by_cases hm : ∃ y, (x,y) ∈ s.val
      · obtain ⟨y,hy⟩ := hm
        rw [sum_eq_single y,ite_eq_left hy]
        · intro z _ hz
          exact ite_eq_right fun he ↦ hz (congrArg Prod.snd
            (show (x,z) = (x,y) from s.property.1 he hy rfl))
        · simp
      · push Not at hm
        simpa [hm] using hw s
    _ = 1 := h₁

theorem pair_count (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  have h := sq_nonneg ((a:ℤ)-b)
  zify
  nlinarith

end BRW.Merged.Star
