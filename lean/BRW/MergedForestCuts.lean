module

public import BRW.MergedConnected

@[expose] public section

/-! The finite model in Dec23 §§1.3 and 2.2, allowing parallel labelled
edges. Acyclicity means that deleting any edge disconnects its endpoints.
Components are described equivalently by paths and by invariant predicates. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

/-- A subset that is a union of components of the edge set F. -/
def Flat (F : Finset E) (A : V → Prop) :=
  ∀ e ∈ F, A (G.ends e).1 ↔ A (G.ends e).2

def Same (F : Finset E) (x y : V) :=
  ∀ A, G.Flat F A → (A x ↔ A y)

def Joined (F : Finset E) (x y : V) :=
  ∃ e ∈ F, G.ends e = (x,y) ∨ G.ends e = (y,x)

def Spans (F : Finset E) := ∀ x y, G.Same F x y

def Forest (F : Finset E) :=
  ∀ e ∈ F, ¬ G.Same (F.erase e) (G.ends e).1 (G.ends e).2

def Tree (T : Finset E) := G.Spans T ∧ G.Forest T

def Separates (F : Finset E) (o z : V) :=
  G.Forest F ∧ ¬ G.Same F o z ∧ ∀ x, G.Same F o x ∨ G.Same F z x

def PathEdge (T : Finset E) (o z : V) (e : E) :=
  e ∈ T ∧ ¬ G.Same (T.erase e) o z

variable {G} {F T : Finset E} {o z x y w : V} {e : E}

theorem Same.refl (x : V) : G.Same F x x := fun _ _ ↦ Iff.rfl

theorem Same.symm (h : G.Same F x y) : G.Same F y x :=
  fun _ ha ↦ (h _ ha).symm

theorem Same.trans (h : G.Same F x y) (k : G.Same F y w) : G.Same F x w :=
  fun _ ha ↦ (h _ ha).trans (k _ ha)

theorem Same.mono (h : G.Same F x y) (hs : F ⊆ T) : G.Same T x y :=
  fun _ ha ↦ h _ (fun e he ↦ ha e (hs he))

theorem same_ends (he : e ∈ F) : G.Same F (G.ends e).1 (G.ends e).2 :=
  fun _ h ↦ h _ he

theorem same_flat (G : Network V E) (F : Finset E) (x : V) : G.Flat F (G.Same F x) :=
  fun _ he ↦ ⟨fun h ↦ h.trans (same_ends he),fun h ↦ h.trans (same_ends he).symm⟩

theorem same_iff (G : Network V E) (F : Finset E) (o z : V) :
    G.Same F o z ↔ Relation.ReflTransGen (G.Joined F) o z := by
  constructor
  · intro h
    have hf : G.Flat F (Relation.ReflTransGen (G.Joined F) o) := by
      intro f hm
      exact ⟨fun hx ↦ hx.tail ⟨f,hm,Or.inl rfl⟩,fun hx ↦ hx.tail ⟨f,hm,Or.inr rfl⟩⟩
    exact (h _ hf).mp .refl
  · intro h
    induction h with
    | refl => exact Same.refl _
    | tail _ h ih =>
      obtain ⟨f,hf,he|he⟩ := h
      · have hh : G.Same F (G.ends f).1 (G.ends f).2 := same_ends hf
        rw [he] at hh
        exact ih.trans hh
      · have hh : G.Same F (G.ends f).1 (G.ends f).2 := same_ends hf
        rw [he] at hh
        exact ih.trans hh.symm

theorem Forest.mono (h : G.Forest T) (hs : F ⊆ T) : G.Forest F := by
  intro e he hk
  exact h e (hs he) (hk.mono (erase_subset_erase _ hs))

/-- Cutting an edge of the o-to-z path leaves exactly two components. -/
theorem Tree.cut (h : G.Tree T) (hp : G.PathEdge T o z e) :
    G.Separates (T.erase e) o z := by
  refine ⟨h.2.mono (erase_subset _ _),hp.2,?_⟩
  let U := T.erase e
  let a := (G.ends e).1
  let b := (G.ends e).2
  let P := fun v ↦ G.Same U a v ∨ G.Same U b v
  have hf : G.Flat T P := by
    intro f hm
    by_cases he : f = e
    · subst f
      exact iff_of_true (Or.inl (Same.refl a)) (Or.inr (Same.refl b))
    · have hg : f ∈ U := mem_erase.mpr ⟨he,hm⟩
      exact or_congr (same_flat G U a f hg) (same_flat G U b f hg)
  have hv (v : V) : P v := (h.1 a v P hf).mp (Or.inl (Same.refl a))
  intro x
  rcases hv o with ho|ho <;> rcases hv z with hz|hz
  · exact (hp.2 (ho.symm.trans hz)).elim
  · exact (hv x).imp (ho.symm.trans) (hz.symm.trans)
  · exact (hv x).symm.imp (ho.symm.trans) (hz.symm.trans)
  · exact (hp.2 (ho.symm.trans hz)).elim

/-- Inserting an edge between components cannot create a cycle. -/
theorem Forest.join (h : G.Forest F)
    (he : ¬G.Same F (G.ends e).1 (G.ends e).2) : G.Forest (insert e F) := by
  have hn : e ∉ F := fun h ↦ he (same_ends h)
  intro f hf
  rcases mem_insert.mp hf with rfl|hf
  · rwa [erase_insert hn]
  intro hlink
  apply h f hf
  intro A ha
  let R := G.Same F (G.ends e).1
  have hr := same_flat G F (G.ends e).1
  by_cases hh : A (G.ends e).1 ↔ A (G.ends e).2
  · apply hlink A
    intro g hg
    obtain ⟨hne,hg⟩ := mem_erase.mp hg
    rcases mem_insert.mp hg with rfl|hg
    · exact hh
    · exact ha g (mem_erase.mpr ⟨hne,hg⟩)
  · have hflat : G.Flat ((insert e F).erase f) (fun v ↦ A v ↔ R v) := by
      intro g hg
      obtain ⟨hne,hg⟩ := mem_erase.mp hg
      rcases mem_insert.mp hg with hge|hg
      · subst g
        have h₁ : R (G.ends e).1 := Same.refl _
        have h₂ : ¬ R (G.ends e).2 := he
        simp only [h₁,h₂,iff_true,iff_false]
        tauto
      · exact iff_congr (ha _ (mem_erase.mpr ⟨hne,hg⟩)) (hr g hg)
    have hc := hlink _ hflat
    have hd : R (G.ends f).1 ↔ R (G.ends f).2 := hr f hf
    tauto

end BRW.Merged.Network
