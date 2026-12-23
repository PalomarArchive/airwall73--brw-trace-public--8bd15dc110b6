module

public import BRW.SimplifiedDimerWindowIntegral

@[expose] public section

/-! Recover the full root-side name set and the physical network boundary
of a bounded actual Kesten cut from one deterministic spatial box. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- The names of the actual contracted colonies in the finite root component. -/
def rayRootNames (Z : MarkedInput d) (n : ℕ) : Set Name := Z.2.1 '' rayRootKeys Z.1 n

/-- Each physical boundary bond is oriented from the root component;
two bonds between the same pair of names are distinguished by their sites. -/
def rayBoundary (hd : 2≤d) (Z : MarkedInput d) (n : ℕ) : Set (Name × Name × Site d × Site d) :=
  {e | e.1∈rayRootNames Z n ∧ e.2.1∉rayRootNames Z n ∧ (sampledObservation hd Z).hasBond e.1 e.2.1 e.2.2}

/-- Read root-side names of colonies whose particles appear in the core
on the root side of the addressed child cut. -/
def windowRootNames (Q : Finset (Site d)) (W : Window d) (f : List ℕ → Name) (v : List ℕ) : Set Name :=
  {a | ∃ w x, ¬v <+: w ∧ windowSite W w=some x ∧ x∈Q ∧ f (windowOwner W w)=a}

/-- The complete physical boundary readout inside a cut window. Visits
are witnesses for membership; the named physical edge itself is the element. -/
def windowBoundary (Q : Finset (Site d)) (W : Window d) (f : List ℕ → Name) (v : List ℕ) : Set (Name × Name × Site d × Site d) :=
  {e | ∃ w u x y, ¬v <+: w ∧ v <+: u ∧ windowSite W w=some x ∧ windowSite W u=some y ∧
    x∈Q ∧ e.2.2.1∈Q ∧ e.2.2∈bonds (base x) (base y) ∧ f (windowOwner W w)=e.1 ∧ f (windowOwner W u)=e.2.1}

/-- A root-side named colony in an actual external cut is recognized by
the addresses of any of its particles. -/
theorem rayRootNames_iff (Z : MarkedInput d) (n : ℕ) (external : externalRayStep Z.1 n)
    (names : Function.Injective Z.2.1) {w : List ℕ} (hw : w∈kestenTree Z.1.1) :
    wordName Z w∈rayRootNames Z n ↔ ¬ spine Z.1.1 (n+1) <+: w := by
  constructor
  · rintro ⟨k,hk,e⟩; exact (rayRootKeys_owner Z.1 external hw).mp (names e ▸ hk)
  · exact fun h ↦ ⟨_,(rayRootKeys_owner Z.1 external hw).mpr h,rfl⟩

/-- Reading a dimer of the actual public observation is equivalent to
reading the common name and the dimer base of a living particle. -/
theorem named_dimer_iff (hd : 2≤d) (Z : MarkedInput d) (a : Name) (b : Site d) :
    (a,b)∈(sampledObservation hd Z).dimers ↔ ∃ w∈kestenTree Z.1.1, wordName Z w=a ∧ base (position 0 Z.1.2 w)=b := by
  constructor
  · rintro ⟨C,eq⟩
    induction C using Quot.inductionOn with
    | _ w => exact ⟨w.val,w.property,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨w,hw,ha,hb⟩; exact ⟨colonyOf 0 Z.1 ⟨w,hw⟩,Prod.ext ha hb⟩

/-- Both sites of every dimer meeting the first halo are visible in
the larger cut window. -/
theorem dimer_visible (Q : Finset (Site d)) {x : Site d} (hx : x∈withNeighbours Q) :
    sites (base x)⊆cutWindow Q := fun _ h ↦ mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_union_left _ h⟩)

/-- At bounded root-side size the local readout returns all the original
root-side names, including colonies represented by many particles. -/
theorem window_root_names_eq (Z : MarkedInput d) (n t : ℕ) (finite : (rayRootKeys Z.1 n).Finite) (bound : (rayRootKeys Z.1 n).ncard≤t) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowRootNames Q (kestenWindow (cutWindow Q) Z.1) Z.2.1 (spine Z.1.1 (n+1))=rayRootNames Z n := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  have full (w : List ℕ) (h : position 0 Z.1.2 w∈Q) := dimer_visible Q (mem_union_left _ h : position 0 Z.1.2 w∈withNeighbours Q)
  ext a
  constructor
  · rintro ⟨w,x,pre,hx,hq,rfl⟩
    obtain ⟨hw,rfl,_⟩ := (windowSite_kesten ..).mp hx
    rw [windowOwner_kesten _ _ w hw (full w hq)]
    exact ⟨_,⟨w,⟨hw,pre⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨w,⟨hw,pre⟩,rfl⟩,rfl⟩
    have hq : position 0 Z.1.2 w∈Q := rayRootKeys_box Z.1 n t finite bound w hw pre _ rfl
    refine ⟨w,_,pre,(windowSite_kesten ..).mpr ⟨hw,rfl,full w hq (mem_sites_base _)⟩,hq,?_⟩
    rw [windowOwner_kesten _ _ w hw (full w hq)]

/-- Every lattice bond between two specified dimers has its respective
endpoints at the declared dimers and is a real nearest-neighbour step. -/
theorem physicalBond_fields {x y : Site d} {e : Site d × Site d} (he : e∈bonds x y) :
    e.1∈sites x ∧ e.2∈sites y ∧ (lattice d).Adj e.1 e.2 := by
  unfold bonds at he
  split at he
  · simp at he
  · have m := mem_filter.mp he; exact ⟨(mem_product.mp m.1).1,(mem_product.mp m.1).2,m.2⟩

/-- For any eligible external Kesten ray cut, all candidate physical
bonds of its actual public network are recovered from the same box.
The far particle need only occupy the far dimer, not the candidate site. -/
theorem window_boundary_eq (hd : 2≤d) (Z : MarkedInput d) (n t : ℕ) (external : externalRayStep Z.1 n)
    (names : Function.Injective Z.2.1) (finite : (rayRootKeys Z.1 n).Finite) (bound : (rayRootKeys Z.1 n).ncard≤t) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowBoundary Q (kestenWindow (cutWindow Q) Z.1) Z.2.1 (spine Z.1.1 (n+1))=rayBoundary hd Z n := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := kestenWindow (cutWindow Q) Z.1
  have visible (x y : Site d) (e : Site d × Site d) (xq : x∈Q) (eq : e.1∈Q) (bond : e∈bonds (base x) (base y)) :
      sites (base x)⊆cutWindow Q ∧ sites (base y)⊆cutWindow Q := by
    have b := physicalBond_fields bond
    have vis := (endpoints_mem_withNeighbours Q b.2.2 (.inl eq)).2
    exact ⟨dimer_visible Q (mem_union_left _ xq),((base_eq_iff ..).mpr b.2.1) ▸ dimer_visible Q vis⟩
  ext e
  constructor
  · rintro ⟨w,u,x,y,near,far,wx,uy,xq,eq,bond,name₁,name₂⟩
    obtain ⟨hw,rfl,_⟩ := (windowSite_kesten ..).mp wx
    obtain ⟨hu,rfl,_⟩ := (windowSite_kesten ..).mp uy
    have hv := visible _ _ _ xq eq bond
    rw [windowOwner_kesten _ _ w hw hv.1] at name₁
    rw [windowOwner_kesten _ _ u hu hv.2] at name₂
    change wordName Z w=e.1 at name₁; change wordName Z u=e.2.1 at name₂
    refine ⟨name₁ ▸ (rayRootNames_iff Z n external names hw).mpr near,?_,_,_,(named_dimer_iff hd Z _ _).mpr ⟨w,hw,name₁,rfl⟩,
      (named_dimer_iff hd Z _ _).mpr ⟨u,hu,name₂,rfl⟩,bond⟩
    exact name₂ ▸ fun h ↦ ((rayRootNames_iff Z n external names hu).mp h) far
  · rintro ⟨near,far,a,b,ha,hb,bond⟩
    obtain ⟨w,hw,wName,rfl⟩ := (named_dimer_iff hd Z _ _).mp ha
    obtain ⟨u,hu,uName,rfl⟩ := (named_dimer_iff hd Z _ _).mp hb
    have nw := (rayRootNames_iff Z n external names hw).mp (wName ▸ near)
    have fu : spine Z.1.1 (n+1) <+: u := by by_contra h; exact far (uName ▸ (rayRootNames_iff Z n external names hu).mpr h)
    have box := rayRootKeys_box Z.1 n t finite bound w hw nw
    have xq := box _ rfl
    have eq := box _ ((base_eq_iff ..).mpr (physicalBond_fields bond).1)
    have vis := visible _ _ _ xq eq bond
    refine ⟨w,u,_,_,nw,fu,(windowSite_kesten ..).mpr ⟨hw,rfl,vis.1 (mem_sites_base _)⟩,(windowSite_kesten ..).mpr ⟨hu,rfl,vis.2 (mem_sites_base _)⟩,xq,eq,bond,?_,?_⟩
    · rw [windowOwner_kesten _ _ w hw vis.1]; exact wName
    · rw [windowOwner_kesten _ _ u hu vis.2]; exact uName

end BRW.Simplified.Dimer
