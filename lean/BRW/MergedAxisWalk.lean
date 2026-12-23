module

public import BRW.MergedSteps

@[expose] public section

/-! The coordinate order is realized by a block of unit steps. Each
axis contributes precisely its half-open interval of bond labels. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route
open Simplified
variable (u v : Site 5) (i : Fin 5)

def up (a b : ℤ) (z : Site 5) (j : Fin 5) : ℝ :=
  if j = i ∧ z = axis u v i (z i) ∧ a ≤ z i ∧ z i < b then 1 else 0

theorem increasing (a : ℤ) (n : ℕ) :
    Block (axis u v i a) (axis u v i (a+n)) n (up u v i a (a+n)) := by
  induction n with
  | zero =>
    have he : up u v i a a = 0 := by
      funext z j
      simp only [up,Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    simpa only [Nat.cast_zero,add_zero,he] using stay (axis u v i a)
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,axis_step]
    refine ih.append (step (axis u v i (a+n)) i) ?_ ?_ ?_
    · intro z j hz
      unfold up at hz ⊢
      split at hz
      next h =>
        rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2; omega⟩]
        exact one_ne_zero
      · exact (hz rfl).elim
    · intro z j hz
      split at hz
      next h =>
        rcases h with ⟨rfl,rfl⟩
        simp [up,axis_at]
      · exact (hz rfl).elim
    · intro z j
      by_cases h : j = i ∧ z = axis u v i (a+n)
      · obtain ⟨rfl,rfl⟩ := h
        simp [up,axis_at]
      rw [ite_eq_right h,add_zero]
      unfold up
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨hj,hz,h₁,h₂⟩
        exact ⟨hj,hz,h₁,by omega⟩
      · rintro ⟨hj,hz,h₁,h₂⟩
        refine ⟨hj,hz,h₁,?_⟩
        have hne : z i ≠ a+n := fun he ↦ h ⟨hj,he ▸ hz⟩
        omega

theorem increasing' (a b : ℤ) (h : a ≤ b) :
    Block (axis u v i a) (axis u v i b) (b-a).toNat (up u v i a b) := by
  have h₁ := increasing u v i a (b-a).toNat
  rwa [show a + ((b-a).toNat : ℤ) = b by omega] at h₁

theorem axis_iff (z : Site 5) : z = axis u v i (z i) ↔
    (∀ j < i, z j = v j) ∧ (∀ j > i, z j = u j) := by
  constructor
  · intro he
    constructor
    · intro j hj
      simpa [axis,routeCorner,hj.ne,show j.val < i.val from hj] using congrFun he j
    · intro j hj
      simpa [axis,routeCorner,hj.ne',show ¬ j.val < i.val from hj.le.not_gt] using congrFun he j
  · intro h
    ext j
    rcases lt_trichotomy j i with hj|rfl|hj
    · simp [axis,routeCorner,hj.ne,show j.val < i.val from hj,h.1 j hj]
    · simp [axis]
    · simp [axis,routeCorner,hj.ne',show ¬ j.val < i.val from hj.le.not_gt,h.2 j hj]

def component (z : Site 5) (j : Fin 5) := if j = i then routedCrossing u v z j else 0

theorem one_axis : Block (routeCorner u v i.val) (routeCorner u v (i.val+1))
    (axisBonds u v i).card (component u v i) := by
  rw [← axis_start u v i,← axis_finish u v i,axis_card]
  rcases le_total (u i) (v i) with h|h
  · have he : component u v i = up u v i (u i) (v i) := by
      funext z j
      by_cases hj : j = i
      · subst j
        simp only [component,up,axis_iff,routedCrossing,ite_true]
        split_ifs <;> first | rfl | omega | tauto
      · simp [component,up,hj]
    rw [max_eq_right h,min_eq_left h,he]
    exact increasing' u v i _ _ h
  · have he : component u v i = - up u v i (v i) (u i) := by
      funext z j
      by_cases hj : j = i
      · subst j
        simp only [component,up,axis_iff,routedCrossing,ite_true,Pi.neg_apply]
        split_ifs <;> first | rfl | omega | tauto | norm_num
      · simp [component,up,hj]
    rw [max_eq_left h,min_eq_right h,he]
    exact (increasing' u v i _ _ h).reverse

end BRW.Merged.Route
