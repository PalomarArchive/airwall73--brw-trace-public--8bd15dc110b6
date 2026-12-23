module

public import BRW.SimplifiedDimerRayCuts
public import BRW.SimplifiedLocalRecords

@[expose] public section

/-! Recover colony names in a spatial dimer window from the actual
particle record. Ancestors preceding the entrance of a visible colony
may be outside the window; their names are never needed. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical Topology
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- Visible physical site at an addressed word in the local record. -/
def windowSite (W : Window d) (w : List ℕ) : Option (Site d) :=
  match W w with
  | .inl _ => none
  | .inr v => some v.1

/-- Internal edge recognizable from two visible endpoint sites in the same dimer. -/
def windowInternal (W : Window d) (u v : List ℕ) : Prop :=
  ∃ x y, windowSite W u=some x ∧ windowSite W v=some y ∧ base x=base y

/-- Compute a colony representative using only the addressed local record. -/
def windowOwner (W : Window d) (w : List ℕ) : List ℕ :=
  List.reverseRecOn w [] fun u k r ↦ if windowInternal W u (u++[k]) then r else u++[k]

omit [NeZero d] in
/-- Coordinatewise equality reads the real particle and its physical position from a Kesten window. -/
theorem windowSite_kesten (B : Finset (Site d)) (ω : SpatialSample d) (w : List ℕ) (x : Site d) :
    windowSite (kestenWindow B ω) w=some x ↔ w∈kestenTree ω.1 ∧ position 0 ω.2 w=x ∧ x∈B := by
  by_cases hw : w∈kestenTree ω.1
  · by_cases hB : position 0 ω.2 w∈B
    · simp only [windowSite,kestenWindow,entry,ite_eq_left hw,ite_eq_left hB,Option.some.injEq]
      exact ⟨fun e ↦ ⟨hw,e,e ▸ hB⟩,fun h ↦ h.2.1⟩
    · simp only [windowSite,kestenWindow,entry,ite_eq_left hw,ite_eq_right hB,reduceCtorEq,false_iff]
      exact fun h ↦ hB (h.2.1.symm ▸ h.2.2)
  · simp [windowSite,kestenWindow,hw]

/-- Whenever a window includes both sites of the current particle's dimer it recovers the actual colony owner, even when the parent at the entrance is absent from the record. -/
theorem windowOwner_kesten (B : Finset (Site d)) (ω : SpatialSample d) (w : List ℕ) (hw : w∈kestenTree ω.1)
    (hB : sites (base (position 0 ω.2 w))⊆B) :
    windowOwner (kestenWindow B ω) w=owner 0 ω.2 w := by
  induction w using List.reverseRecOn with
  | nil => simp [windowOwner,owner]
  | append_singleton u k ih =>
    have hp := Descriptive.Tree.mem_of_append hw
    let v := u++[k]
    have eq : windowInternal (kestenWindow B ω) u v ↔ base (position 0 ω.2 u)=base (position 0 ω.2 v) := by
      constructor
      · rintro ⟨x,y,hx,hy,he⟩
        rw [((windowSite_kesten ..).mp hx).2.1,((windowSite_kesten ..).mp hy).2.1,he]
      · intro he
        exact ⟨_,_,(windowSite_kesten ..).mpr ⟨hp,rfl,hB ((base_eq_iff ..).mp he)⟩,
          (windowSite_kesten ..).mpr ⟨hw,rfl,hB (mem_sites_base _)⟩,he⟩
    simp only [windowOwner,List.reverseRecOn_concat,owner_child]
    by_cases he : base (position 0 ω.2 u)=base (position 0 ω.2 v)
    · rw [ite_eq_left (eq.mpr he),ite_eq_left he]; exact ih hp (he.symm ▸ hB)
    · rw [ite_eq_right (mt eq.mp he),ite_eq_right he]

/-- The local representative is measurable at every addressed word. -/
theorem measurable_windowOwner (w : List ℕ) : Measurable (fun W : Window d ↦ windowOwner W w) := by
  let _ : MeasurableSingletonClass (Unit ⊕ (Site d × Bool)) := ⟨fun a ↦ by
    cases a with
    | inl u => simpa using (show MeasurableSet ((Sum.inl : Unit → Unit ⊕ (Site d × Bool)) '' {u}) from (measurableSet_singleton u).inl_image)
    | inr v => simpa using (show MeasurableSet ((Sum.inr : Site d × Bool → Unit ⊕ (Site d × Bool)) '' {v}) from (measurableSet_singleton v).inr_image)⟩
  have read (a b) : MeasurableSet {W : Window d | windowInternal W a b} := by
    let compare : (Unit ⊕ (Site d × Bool)) × (Unit ⊕ (Site d × Bool)) → Prop := fun q ↦
      match q with
      | (.inr x,.inr y) => base x.1=base y.1
      | _ => False
    have obs : Measurable (fun W : Window d ↦ (W a,W b)) := (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    have hm := obs (Set.to_countable {q | compare q}).measurableSet
    have eq : {W : Window d | windowInternal W a b} = (fun W : Window d ↦ (W a,W b)) ⁻¹' {q | compare q} := by
      ext W
      change (∃ x y, windowSite W a=some x ∧ windowSite W b=some y ∧ base x=base y) ↔ compare (W a,W b)
      cases ha : W a <;> cases hb : W b <;> simp [compare,windowSite,ha,hb]
    exact eq.symm ▸ hm
  induction w using List.reverseRecOn with
  | nil => simp [windowOwner]
  | append_singleton u k ih => simpa only [windowOwner,List.reverseRecOn_concat] using Measurable.ite (read u (u++[k])) ih (measurable_const (a := u++[k]))

end BRW.Simplified.Dimer
