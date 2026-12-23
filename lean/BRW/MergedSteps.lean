module

public import BRW.MergedRouteGeometry

@[expose] public section

/-! Finite sequences of unit steps with their actual signed crossing
numbers. Concatenation is used only when there is no cancellation
between the blocks, so each used edge stays in the support. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route

abbrev Field := Site 5 → Fin 5 → ℝ

def cross (a b z : Site 5) (i : Fin 5) : ℝ :=
  (if a = z ∧ b = z + unit i then 1 else 0) - (if b = z ∧ a = z + unit i then 1 else 0)

theorem cross_swap (a b z : Site 5) (i : Fin 5) :
    cross a b z i = - cross b a z i := by
  simp [cross]

theorem cross_unit (x z : Site 5) (i j : Fin 5) :
    cross x (x + unit i) z j = if j = i ∧ z = x then 1 else 0 := by
  have hn : ¬ (x + unit i = z ∧ x = z + unit j) := by
    rintro ⟨rfl,h⟩
    have e := congrFun h i
    by_cases he : i = j
    · subst j; simp [unit] at e; omega
    · simp [unit,Pi.single_eq_of_ne he] at e
  have hp : (x = z ∧ x + unit i = z + unit j) ↔ j = i ∧ z = x := by
    constructor
    · rintro ⟨rfl,h⟩
      refine ⟨?_,rfl⟩
      by_contra hne
      have e := congrFun h i
      simp [unit,Pi.single_eq_of_ne (Ne.symm hne)] at e
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  simp only [cross,hp,ite_eq_right hn,sub_zero]

def Uses (J : Field) (a b : Site 5) : Prop :=
  ∃ z i, J z i ≠ 0 ∧ ((a = z ∧ b = z + unit i) ∨ (b = z ∧ a = z + unit i))

def Block (u v : Site 5) (n : ℕ) (J : Field) : Prop :=
  ∃ w : ℕ → Site 5, w 0 = u ∧ w n = v ∧ (∀ k < n, Uses J (w k) (w (k+1))) ∧
    ∀ z i, (∑ k ∈ range n, cross (w k) (w (k+1)) z i) = J z i

theorem stay (u : Site 5) : Block u u 0 0 :=
  ⟨fun _ ↦ u,rfl,rfl,fun k hk ↦ by omega,by simp⟩

theorem step (x : Site 5) (i : Fin 5) :
    Block x (x + unit i) 1 (fun z j ↦ if j = i ∧ z = x then 1 else 0) := by
  refine ⟨fun n ↦ if n = 0 then x else x + unit i,by simp,by simp,?_,?_⟩
  · intro k hk
    have he : k = 0 := by omega
    exact ⟨x,i,by simp,Or.inl (by simp [he])⟩
  · simp [cross_unit]

variable {u v w : Site 5} {n m : ℕ} {J K L : Field}

theorem Block.reverse (h : Block u v n J) : Block v u n (-J) := by
  obtain ⟨x,h₀,h₁,hs,hc⟩ := h
  refine ⟨fun k ↦ x (n-k),by simpa using h₁,by simpa using h₀,?_,?_⟩
  · intro k hk
    obtain ⟨z,i,hz,he⟩ := hs (n-(k+1)) (by omega)
    rw [show n-(k+1)+1 = n-k by omega] at he
    exact ⟨z,i,neg_ne_zero.mpr hz,he.symm⟩
  · intro z i
    rw [Pi.neg_apply,Pi.neg_apply,← hc,← sum_range_reflect (fun k ↦ cross (x k) (x (k+1)) z i),← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show n-1-k+1 = n-k by omega,show n-1-k = n-(k+1) by omega,cross_swap]

theorem Block.append (h : Block u v n J) (h' : Block v w m K)
    (hJ : ∀ z i, J z i ≠ 0 → L z i ≠ 0) (hK : ∀ z i, K z i ≠ 0 → L z i ≠ 0)
    (he : ∀ z i, J z i + K z i = L z i) : Block u w (n+m) L := by
  obtain ⟨x,h₀,h₁,hs,hc⟩ := h
  obtain ⟨y,h₂,h₃,ht,hd⟩ := h'
  let p (k : ℕ) := if k ≤ n then x k else y (k-n)
  have hx (k : ℕ) (hk : k ≤ n) : p k = x k := ite_eq_left hk
  have hy (k : ℕ) : p (n+k) = y k := by
    by_cases hk : k = 0
    · simpa [hk,p] using h₁.trans h₂.symm
    · simp [p,hk]
  refine ⟨p,(hx 0 (Nat.zero_le n)).trans h₀,(hy m).trans h₃,?_,?_⟩
  · intro k hk
    by_cases hkn : k < n
    · rw [hx k hkn.le,hx (k+1) hkn]
      obtain ⟨z,i,hz,ha⟩ := hs k hkn
      exact ⟨z,i,hJ z i hz,ha⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hkn)
      rw [hy,Nat.add_assoc,hy]
      obtain ⟨z,i,hz,ha⟩ := ht j (by omega)
      exact ⟨z,i,hK z i hz,ha⟩
  · intro z i
    rw [sum_range_add,← he,← hc,← hd]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro k hk
      have hkn := mem_range.mp hk
      rw [hx k hkn.le,hx (k+1) hkn]
    · intro k _
      rw [hy,Nat.add_assoc,hy]

end BRW.Merged.Route
