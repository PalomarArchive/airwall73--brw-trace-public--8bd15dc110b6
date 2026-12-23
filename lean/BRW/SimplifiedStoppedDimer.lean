module

public import BRW.SimplifiedDimerCoefficients

@[expose] public section

/-! The finite labelled configurations of a stopped ordinary tree in one
dimer. Only internal offspring and incoming directions through the first
exits are read. The address of an exit distinguishes incidences even when
two labels prescribe the same lattice step. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Particles seen before the first exit from the dimer, including their entire ancestral path. -/
def interior (a x : Site d) (X : Ord.Sample d) : Set (List ℕ) :=
  {w | w ∈ ordinaryTree X.1 ∧ ∀ u, u <+: w → position x X.2 u ∈ sites a}

/-- The root is internal whenever its entrance lies in the dimer. -/
theorem root_interior {a x : Site d} (hx : x ∈ sites a) (X : Ord.Sample d) : [] ∈ interior a x X :=
  ⟨root_mem_ordinaryTree _, fun u hu ↦ by simpa [List.prefix_nil.mp hu] using hx⟩

/-- Every prefix of an internal word is itself internal. -/
theorem interior_prefix {a x : Site d} {X : Ord.Sample d} {u v : List ℕ}
    (hv : v ∈ interior a x X) (hu : u <+: v) : u ∈ interior a x X := by
  obtain ⟨t,rfl⟩ := hu
  exact ⟨Descriptive.Tree.mem_of_append hv.1,fun w hw ↦ hv.2 w (hw.trans (List.prefix_append u t))⟩

/-- An internal child is a legal child of an internal parent with its new position inside. -/
theorem child_interior {a x : Site d} (X : Ord.Sample d) (u : List ℕ) (k : ℕ) :
    u++[k] ∈ interior a x X ↔ u ∈ interior a x X ∧ k < X.1 u ∧ position x X.2 (u++[k]) ∈ sites a := by
  constructor
  · intro h
    exact ⟨interior_prefix h (List.prefix_append ..),((child_mem_ordinaryTree ..).mp h.1).2,h.2 _ (by simp)⟩
  · rintro ⟨h,hk,hin⟩
    refine ⟨(child_mem_ordinaryTree ..).mpr ⟨h.1,hk⟩,fun v hv ↦ ?_⟩
    rcases List.prefix_concat_iff.mp hv with rfl | hv
    · exact hin
    · exact h.2 _ hv

/-- The first exit is a legal child of an internal particle with its new position outside. -/
theorem child_exit {a x : Site d} (X : Ord.Sample d) (u : List ℕ) (k : ℕ) :
    u++[k] ∈ exits a x X ↔ u ∈ interior a x X ∧ k < X.1 u ∧ position x X.2 (u++[k]) ∉ sites a := by
  constructor
  · rintro ⟨_,hl,ho,hanc⟩
    obtain ⟨ht,hk⟩ := (child_mem_ordinaryTree ..).mp hl
    refine ⟨⟨ht,fun v hv ↦ hanc _ (hv.trans (List.prefix_append ..)) ?_⟩,hk,ho⟩
    intro he
    have := hv.length_le
    simp [he] at this
  · rintro ⟨h,hk,ho⟩
    exact ⟨by simp,(child_mem_ordinaryTree ..).mpr ⟨h.1,hk⟩,ho,
      fun v hv hn ↦ h.2 _ ((List.prefix_concat_iff.mp hv).resolve_left hn)⟩

/-- Two coordinate arrays agreeing on the internal degrees and the steps up to
the boundary have exactly the same stopped tree, positions and exits. -/
theorem stopped_congr {a x : Site d} (hx : x ∈ sites a) (X Y : Ord.Sample d)
    (hdg : ∀ w ∈ interior a x X, Y.1 w = X.1 w)
    (hst : ∀ w, w ≠ [] → w ∈ interior a x X ∨ w ∈ exits a x X → Y.2 w = X.2 w) :
    interior a x Y = interior a x X ∧ exits a x Y = exits a x X ∧
      ∀ w, w ∈ interior a x X ∨ w ∈ exits a x X → position x Y.2 w = position x X.2 w := by
  have fact (w : List ℕ) : (w ∈ interior a x Y ↔ w ∈ interior a x X) ∧
      (w ∈ exits a x Y ↔ w ∈ exits a x X) ∧
      (w ∈ interior a x X ∨ w ∈ exits a x X → position x Y.2 w = position x X.2 w) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨iff_of_true (root_interior hx _) (root_interior hx _),
        iff_of_false (fun h ↦ h.1 rfl) (fun h ↦ h.1 rfl),fun _ ↦ by simp⟩
    | append_singleton u k ih =>
      by_cases hp : u ∈ interior a x X
      · have hy := ih.1.mpr hp
        by_cases hk : k < X.1 u
        · have hpos : position x Y.2 (u++[k]) = position x X.2 (u++[k]) := by
            rw [position_child,position_child,ih.2.2 (.inl hp),hst _ (by simp)]
            by_cases h : position x X.2 (u++[k]) ∈ sites a
            · exact .inl ((child_interior ..).mpr ⟨hp,hk,h⟩)
            · exact .inr ((child_exit ..).mpr ⟨hp,hk,h⟩)
          simp only [child_interior,child_exit,hpos,hdg u hp,hp,hy,hk,true_and,iff_self,
            implies_true,and_self]
        · simp [child_interior,child_exit,hdg u hp,hk]
      · have hy := mt ih.1.mp hp
        simp [child_interior,child_exit,hp,hy]
  exact ⟨Set.ext fun w ↦ (fact w).1,Set.ext fun w ↦ (fact w).2.1,fun w ↦ (fact w).2.2⟩

/-- Direction coordinates read by a fixed internal address set and exit labelling. -/
def stoppedSteps {L : Type*} [Fintype L] (V : Finset (List ℕ)) (g : L → List ℕ) : Finset (List ℕ) :=
  V.erase [] ∪ univ.image g

/-- The finite offspring and step data for a fixed labelled internal shape. -/
abbrev StoppedFields {L : Type*} [Fintype L] (d : ℕ) (V : Finset (List ℕ)) (g : L → List ℕ) :=
  (↥V → ℕ) × (↥(stoppedSteps V g) → Dir d)

/-- The ordinary-field cylinder of a labelled finite configuration. -/
def stoppedCylinder {L : Type*} [Fintype L] {V : Finset (List ℕ)} {g : L → List ℕ}
    (c : StoppedFields d V g) : Set (Ord.Sample d) :=
  {X | (∀ w : V, X.1 w = c.1 w) ∧ ∀ w : stoppedSteps V g, X.2 w = c.2 w}

/-- A cylinder is compatible if it is realized as precisely this labelled stopped tree. -/
def Realized {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : (I.erase j) → List ℕ) (V : Finset (List ℕ)) (c : StoppedFields d V g) : Prop :=
  ∃ X ∈ stoppedCylinder c, interior a (port j).inside X = V ∧ Fits port I j g X

/-- Every sample in a realized cylinder has its specified interior and complete assignment of exit bonds. -/
theorem realized_cylinder {a : Site d} {port : ℕ → Port a} {I : Finset ℕ} {j : ℕ} {g : (I.erase j) → List ℕ}
    {V : Finset (List ℕ)} {c : StoppedFields d V g} (hc : Realized port I j g V c)
    {Y : Ord.Sample d} (hy : Y ∈ stoppedCylinder c) :
    interior a (port j).inside Y = V ∧ Fits port I j g Y := by
  obtain ⟨X,hx,hV,hinj,hex,hbond⟩ := hc
  have hdg w (hw : w ∈ interior a (port j).inside X) : Y.1 w = X.1 w := by
    rw [hV] at hw
    exact (hy.1 ⟨_,hw⟩).trans (hx.1 ⟨_,hw⟩).symm
  have hst w (hn : w ≠ []) (hw : w ∈ interior a (port j).inside X ∨ w ∈ exits a (port j).inside X) :
      Y.2 w = X.2 w := by
    have hs : w ∈ stoppedSteps V g := by
      rcases hw with hw | hw
      · exact mem_union_left _ (mem_erase.mpr ⟨hn,by rwa [hV] at hw⟩)
      · obtain ⟨b,rfl⟩ := hex.symm ▸ hw
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ b))
    exact (hy.2 ⟨_,hs⟩).trans (hx.2 ⟨_,hs⟩).symm
  obtain ⟨hi,he,hp⟩ := stopped_congr (port j).inside_mem X Y hdg hst
  refine ⟨hi.trans hV,hinj,hex.trans he.symm,fun b ↦ ?_⟩
  have hb : g b ∈ exits a (port j).inside X := hex ▸ Set.mem_range_self b
  have hu : (g b).dropLast ∈ interior a (port j).inside X := by
    generalize hw : g b = w at hb ⊢
    induction w using List.reverseRecOn with
    | nil => exact (hb.1 rfl).elim
    | append_singleton u k _ => simpa using ((child_exit ..).mp hb).1
  exact ⟨(hp _ (.inl hu)).trans (hbond b).1,(hp _ (.inr hb)).trans (hbond b).2⟩

end BRW.Simplified.Dimer
