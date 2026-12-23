module

public import BRW.SimplifiedDimerMarking

@[expose] public section

/-! A fixed countable set of keys for the random dimer contraction. The
representative is the highest ancestor reached using only internal edges.
Independent names and marks can therefore be read on ordinary word indices. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical
namespace BRW.Simplified.Dimer
open Colonies (Particle ParticleAdj)
/-- Colony representatives carry the discrete measurable structure on genealogical words. -/
scoped instance wordSpace : MeasurableSpace (List ℕ) := ⊤

/-- Every set of representative words is measurable. -/
scoped instance wordDiscrete : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ ↦ trivial⟩
variable {d : ℕ} [NeZero d]

/-- Highest ancestor in the same connected dimer component along the root path. -/
def owner (y : Site d) (δ : StepField d) (w : List ℕ) : List ℕ :=
  List.reverseRecOn w [] fun u k o ↦
    if base (position y δ u) = base (position y δ (u++[k])) then o else u++[k]

/-- A child starts a new colony exactly when its lattice step crosses the boundary of its dimer. -/
theorem owner_child (y : Site d) (δ : StepField d) (u : List ℕ) (k : ℕ) :
    owner y δ (u++[k]) = if base (position y δ u)=base (position y δ (u++[k])) then owner y δ u else u++[k] := by
  simp only [owner,List.reverseRecOn_concat]

/-- The representative at each fixed address is a measurable function of the independent steps. -/
theorem measurable_owner (y : Site d) (w : List ℕ) : Measurable (fun δ : StepField d ↦ owner y δ w) := by
  induction w using List.reverseRecOn with
  | nil => simp [owner]
  | append_singleton u k ih =>
    simp only [owner_child]
    exact Measurable.ite (measurableSet_eq_fun ((measurable_of_countable base).comp (measurable_position y u))
      ((measurable_of_countable base).comp (measurable_position y _))) ih measurable_const

/-- The representative does not depend on the particle chosen from a dimer colony. -/
def colonyKey (y : Site d) (ω : SpatialSample d) : Colony y ω → List ℕ :=
  Quot.lift (fun u ↦ owner y ω.2 u.val) fun u v h ↦ by
    obtain ⟨hstep,he⟩ := h
    rcases hstep with ⟨k,hv⟩ | ⟨k,hu⟩
    · rw [hv] at he ⊢; rw [owner_child,ite_eq_left he]
    · rw [hu] at he ⊢; rw [owner_child,ite_eq_left he.symm]

/-- The key of a living particle is a living ancestor in precisely its own colony. -/
theorem owner_particle (y : Site d) (ω : SpatialSample d) (w : List ℕ) (hw : w∈kestenTree ω.1) :
    ∃ h : owner y ω.2 w ∈ kestenTree ω.1, colonyOf y ω ⟨owner y ω.2 w,h⟩=colonyOf y ω ⟨w,hw⟩ := by
  induction w using List.reverseRecOn with
  | nil => simp only [owner,List.reverseRecOn_nil]; exact ⟨hw,trivial⟩
  | append_singleton u k ih =>
    have hp : u∈kestenTree ω.1 := Descriptive.Tree.mem_of_append hw
    rw [owner_child]
    split
    next h =>
      obtain ⟨hl,hh⟩ := ih hp
      exact ⟨hl,hh.trans (Quot.sound ⟨Or.inl ⟨k,rfl⟩,h⟩ : colonyOf y ω ⟨u,hp⟩=colonyOf y ω ⟨u++[k],hw⟩)⟩
    next => exact ⟨hw,rfl⟩

/-- Distinct connected colonies have distinct keys even if they occupy the very same dimer. -/
theorem colonyKey_injective (y : Site d) (ω : SpatialSample d) : Function.Injective (colonyKey y ω) := by
  intro C D
  induction C using Quot.inductionOn with
  | _ u =>
    induction D using Quot.inductionOn with
    | _ v =>
      intro h
      obtain ⟨hu,he⟩ := owner_particle y ω u.val u.property
      obtain ⟨hv,hf⟩ := owner_particle y ω v.val v.property
      exact he.symm.trans ((congrArg (colonyOf y ω) (Subtype.ext h)).trans hf)

/-- External ports use ordered particle addresses, while the formal port uses its own key. -/
abbrev PortKey := Option (List ℕ × List ℕ)

/-- Concrete predicate for whether a port belongs to the inventory at a representative. -/
def hasPortKey (ω : SpatialSample d) (r : List ℕ) : PortKey → Prop
  | none => r=[]
  | some (u,v) => u∈kestenTree ω.1 ∧ v∈kestenTree ω.1 ∧
    ((∃ k : ℕ, v=u++[k]) ∨ ∃ k : ℕ, u=v++[k]) ∧ owner 0 ω.2 u=r ∧ owner 0 ω.2 v≠r

/-- At every fixed key these random inventories are measurable, including the formal root port. -/
theorem measurableSet_hasPortKey (r : List ℕ) (b : PortKey) : MeasurableSet {ω : SpatialSample d | hasPortKey ω r b} := by
  cases b with
  | none => exact MeasurableSet.const _
  | some q =>
    rcases q with ⟨u,v⟩
    exact (measurable_fst (measurableSet_mem_kestenTree u)).inter ((measurable_fst (measurableSet_mem_kestenTree v)).inter
      ((MeasurableSet.const _).inter ((measurableSet_eq_fun ((measurable_owner 0 u).comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun ((measurable_owner 0 v).comp measurable_snd) measurable_const).compl)))

/-- The key inventory is exactly the image of the true incidences of the contracted genealogy. -/
theorem hasPortKey_iff {ω : SpatialSample d} (C : Colony 0 ω) (b : PortKey) :
    hasPortKey ω (colonyKey 0 ω C) b ↔ ∃ i : Incidence ω C, i.key=b := by
  cases b with
  | none =>
    constructor
    · intro h
      exact ⟨.formal ((colonyKey_injective 0 ω) (by simpa [colonyKey,owner,Colonies.root,colonyOf] using h.symm)),rfl⟩
    · rintro ⟨i,hi⟩
      cases i with
      | formal hc => rw [← hc]; simp [hasPortKey,colonyKey,colonyOf,Colonies.root,owner]
      | external => cases hi
  | some q =>
    obtain ⟨u,v⟩ := q
    constructor
    · rintro ⟨hu,hv,ha,hi,ho⟩
      exact ⟨.external ⟨u,hu⟩ ⟨v,hv⟩ ha ((colonyKey_injective 0 ω) hi) (fun h ↦ ho (congrArg (colonyKey 0 ω) h)),rfl⟩
    · rintro ⟨i,hi⟩
      cases i with
      | formal => cases hi
      | external x z ha hin hout =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
        exact ⟨x.property,z.property,ha,congrArg (colonyKey 0 ω) hin,fun h ↦ hout (colonyKey_injective 0 ω (a₁ := colonyOf 0 ω z) (a₂ := C) h)⟩

end BRW.Simplified.Dimer
