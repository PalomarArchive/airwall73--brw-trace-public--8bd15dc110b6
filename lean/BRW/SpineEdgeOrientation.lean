module

public import BRW.CrossingPotentialConditional
public import BRW.SpineCandidates

@[expose] public section

/-! Identification of the marked-spine counts of §3.4 with the two
indicators of the actual traversal direction. The parent terminal is
the terminal from which the outward spine departs. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace BRW.Cut

/-- Either terminal name identifies the underlying spine edge depth. -/
theorem namedSpineEdge_injective (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) : Function.Injective (namedSpineEdge ω f) := by
  intro n m h
  have he := congrArg (fun e : NamedEdge 5 ↦ e.1.name) h
  unfold namedSpineEdge at he
  dsimp only at he
  split at he <;> split at he <;>
    have ha := congrArg (fun t : Terminal (kestenTree ω.1) ↦ t.val.1.length)
      (Sum.inr.inj (hf he)) <;>
    change (spine ω.1 (n+1)).length = (spine ω.1 (m+1)).length at ha <;>
    simpa only [length_spine, Nat.add_right_cancel_iff] using ha

/-- At depth n the spine uses this candidate, and its departure terminal is
the first terminal for a forward traversal or the second for a reverse one. -/
def traversalAt (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (n : ℕ) (e : NamedEdge 5) (forward : Bool) : Prop :=
  namedSpineEdge ω f n = e ∧
    (if forward then e.1 else e.2) = namedTerminal (position 0 ω.2) f (spineParentTerminal ω.1 n)

theorem crossingTest_eq_traversalAt (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) (D : Observations 5) (n : ℕ) (e : NamedEdge 5) (b : Bool) :
    crossingTest (fun _ ↦ e) b ⟨D, kestenRootSide ω.1 f n, namedSpineEdge ω f n⟩ =
      if traversalAt ω f n e b then 1 else 0 := by
  let A := kestenRootSide ω.1 f n
  let p := namedTerminal (position 0 ω.2) f (spineParentTerminal ω.1 n)
  let c := namedTerminal (position 0 ω.2) f (spineChildTerminal ω.1 n)
  let en := namedSpineEdge ω f n
  have hp : p.carrier ∈ A := (mem_kestenRootSide_iff ω.1 f hf n _).mpr (spineParent_mem_rootSideStars ω.1 n)
  have hc : c.carrier ∉ A := mt (mem_kestenRootSide_iff ω.1 f hf n _).mp (spineChild_notMem_rootSideStars ω.1 n)
  have hcp : c ≠ p := fun h ↦ hc (h.symm ▸ hp)
  have hends : en = (p,c) ∨ en = (c,p) := by
    unfold en namedSpineEdge
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold crossingTest
  refine if_congr ?_ rfl rfl
  change (en = e ∧ (if b then e.1.carrier else e.2.carrier) ∈ A ∧
      (if b then e.2.carrier else e.1.carrier) ∉ A) ↔
    (en = e ∧ (if b then e.1 else e.2) = p)
  by_cases he : en = e
  · subst e
    rcases hends with hed | hed <;> cases b <;> simp [hed, hp, hc, hcp]
  · simp [he]

/-- The conditional cut intensity integrates the indicators in this
identity. Each directional count on the original spine is zero or one. -/
theorem spineCrossingCount_eq_indicator (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) (D : Observations 5) (e : NamedEdge 5) (b : Bool) :
    (∑' n, crossingTest (fun _ ↦ e) b ⟨D, kestenRootSide ω.1 f n, namedSpineEdge ω f n⟩) =
      if ∃ n, traversalAt ω f n e b then 1 else 0 := by
  simp_rw [crossingTest_eq_traversalAt ω f hf D]
  by_cases h : ∃ n, traversalAt ω f n e b
  · rw [ite_eq_left h]
    obtain ⟨n, hn⟩ := h
    rw [tsum_eq_single n]
    · simp [hn]
    · intro m hm
      apply ite_eq_right
      exact fun h' ↦ hm (namedSpineEdge_injective ω f hf (h'.1.trans hn.1.symm))
  · have hn (n : ℕ) : ¬traversalAt ω f n e b := fun ht ↦ h ⟨n,ht⟩
    simp [hn]

theorem traversal_directions_disjoint (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) (e : NamedEdge 5) :
    (∃ n, traversalAt ω f n e true) → ¬(∃ n, traversalAt ω f n e false) := by
  rintro ⟨n, hn⟩ ⟨m, hm⟩
  have hnm := namedSpineEdge_injective ω f hf (hn.1.trans hm.1.symm)
  subst m
  have hcar : (namedSpineEdge ω f n).1.carrier = (namedSpineEdge ω f n).2.carrier := by
    rw [hn.1]
    exact congrArg NamedTerminal.carrier (hn.2.trans hm.2.symm)
  have hp := (mem_kestenRootSide_iff ω.1 f hf n _).mpr (spineParent_mem_rootSideStars ω.1 n)
  have hc := mt (mem_kestenRootSide_iff ω.1 f hf n _).mp (spineChild_notMem_rootSideStars ω.1 n)
  unfold namedSpineEdge at hcar
  dsimp only at hcar
  split at hcar <;> dsimp only [namedTerminal] at hcar
  · exact hc (hcar ▸ hp)
  · exact hc (hcar.symm ▸ hp)

/-- Equation X of §3.4, on the actual (unconditioned) spine. -/
def signedSpineTraversal (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (e : NamedEdge 5) : ℝ :=
  (if ∃ n, traversalAt ω f n e true then 1 else 0) -
  (if ∃ n, traversalAt ω f n e false then 1 else 0)

theorem signedSpineTraversal_eq_counts (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (hf : Function.Injective f) (D : Observations 5) (e : NamedEdge 5) :
    signedSpineTraversal ω f e =
      (∑' n, crossingTest (fun _ ↦ e) true ⟨D, kestenRootSide ω.1 f n, namedSpineEdge ω f n⟩).toReal -
      (∑' n, crossingTest (fun _ ↦ e) false ⟨D, kestenRootSide ω.1 f n, namedSpineEdge ω f n⟩).toReal := by
  rw [spineCrossingCount_eq_indicator ω f hf D e true, spineCrossingCount_eq_indicator ω f hf D e false]
  unfold signedSpineTraversal
  split_ifs <;> norm_num

theorem signedSpineTraversal_mem (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1))
    (e : NamedEdge 5) : signedSpineTraversal ω f e ∈ ({-1, 0, 1} : Set ℝ) := by
  unfold signedSpineTraversal
  split_ifs <;> norm_num

end BRW.Cut
