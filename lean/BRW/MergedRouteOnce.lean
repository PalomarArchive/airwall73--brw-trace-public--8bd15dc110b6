module

public import BRW.MergedRouteWalk

@[expose] public section

/-! Dec23 §§6.1–2. Signed crossings determine the actual list of
unordered bonds without repetition, also for the reversed route. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Merged.Route
open Five Simplified

theorem positive_eq {x y : Site 5} {i j : Fin 5}
    (h : s(x,x+unit i) = s(y,y+unit j)) : x = y ∧ i = j := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,he⟩|⟨h₁,h₂⟩
  · refine ⟨rfl,?_⟩
    by_contra hne
    have hh := congrFun he i
    simp [unit,Pi.single_eq_of_ne hne] at hh
  · have hu := congrFun h₁ i
    have hv := congrFun h₂ i
    by_cases h : i = j
    · subst j; simp [unit] at hu hv; omega
    · simp [unit,Pi.single_eq_of_ne h] at hu hv; omega

/-- If a sequence of the prescribed length has the prescribed signed
counts, there is no spare step for a repeated traversal in either direction. -/
theorem once (u v : Site 5) (w : ℕ → Site 5)
    (h : ∀ z i, z ∈ axisBonds u v i →
      (∑ k ∈ range (routeLength u v), cross (w k) (w (k+1)) z i) ≠ 0) :
    Function.Injective (fun k : Fin (routeLength u v) ↦ s(w k.val,w (k.val+1))) := by
  let S := Σ i : Fin 5, ↥(axisBonds u v i)
  let label (e : S) := s(e.2.val,e.2.val + unit e.1)
  have hinj : Function.Injective label := by
    rintro ⟨i,z⟩ ⟨j,y⟩ he
    obtain ⟨he,rfl⟩ := positive_eq he
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have exists_step (e : S) : ∃ k : Fin (routeLength u v), s(w k.val,w (k.val+1)) = label e := by
    by_contra! hne
    apply h e.2.val e.1 e.2.property
    apply sum_eq_zero
    intro k hk
    have he := hne ⟨k,mem_range.mp hk⟩
    have hf : ¬(w k = e.2.val ∧ w (k+1) = e.2.val + unit e.1) :=
      fun ha ↦ he (Sym2.eq_iff.mpr (.inl ha))
    have hb : ¬(w (k+1) = e.2.val ∧ w k = e.2.val + unit e.1) :=
      fun ha ↦ he (Sym2.eq_iff.mpr (.inr ha.symm))
    simp [cross,hf,hb]
  choose f hf using exists_step
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro e e' he
      apply hinj
      rw [← hf,← hf,he]
    · rw [Fintype.card_fin]
      simp [S,routeLength]
  intro k l
  obtain ⟨e,rfl⟩ := hb.2 k
  obtain ⟨a,rfl⟩ := hb.2 l
  intro he
  exact congrArg f (hinj ((hf e).symm.trans (he.trans (hf a))))

theorem actual_once [shiftPower : ShiftExponent] (D : Observations 5)
    (Z : Fin 5 → ℝ) (x y : Site 5) (w : ℕ → Site 5)
    (h : ∀ z i, (∑ k ∈ range (routeLength (shiftedSite D Z x) (shiftedSite D Z y)),
      cross (w k) (w (k+1)) z i) = displacedStep D Z x y z i) :
    Function.Injective (fun k : Fin (routeLength (shiftedSite D Z x) (shiftedSite D Z y)) ↦
      s(w k.val,w (k.val+1))) := by
  by_cases hx : x = (bondEnds s(x,y)).1
  · apply once
    intro z i hz
    rw [h,displacedStep,ite_eq_left hx]
    exact (uses_axis _ _ _ _).mpr hz
  · rw [length_swap] at h ⊢
    apply once
    intro z i hz
    rw [h,displacedStep,ite_eq_right hx]
    exact neg_ne_zero.mpr ((uses_axis _ _ _ _).mpr hz)

end BRW.Merged.Route
