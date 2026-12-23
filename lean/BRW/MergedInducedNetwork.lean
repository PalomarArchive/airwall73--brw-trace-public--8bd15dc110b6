module

public import BRW.MergedTreeComparison

@[expose] public section

/-! Finite free-boundary restrictions on a common ambient labelled
network. Passing to a larger domain respects both labels and costs. -/

noncomputable section
open Finset
open scoped Classical
namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def internal (A : Finset V) : Finset E :=
  (G.edgesAt A).filter fun e ↦ (G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ A

@[simp] theorem mem_internal (A : Finset V) (e : E) :
    e ∈ G.internal A ↔ (G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ A := by
  rw [internal,mem_filter,mem_edgesAt]
  tauto

theorem internal_mono {A B : Finset V} (h : A ⊆ B) : G.internal A ⊆ G.internal B := by
  intro e he
  rw [mem_internal] at *
  exact ⟨h he.1,h he.2⟩

def inducedEnds (A : Finset V) (e : G.internal A) : A × A :=
  (⟨(G.ends e).1, ((G.mem_internal A e.val).mp e.property).1⟩,
   ⟨(G.ends e).2, ((G.mem_internal A e.val).mp e.property).2⟩)

def induced (A : Finset V) : Network A (G.internal A) where
  ends := G.inducedEnds A
  inc x := univ.filter fun e ↦ (G.inducedEnds A e).1 = x ∨ (G.inducedEnds A e).2 = x
  mem_inc := by simp
  c e := G.c e
  pos e := G.pos e

theorem induced_adj (A : Finset V) (x y : A) :
    (G.induced A).Adj x y ↔ G.Adj x y := by
  rw [(G.induced A).adj_iff,G.adj_iff]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,by simpa only [induced,inducedEnds,Prod.ext_iff,Subtype.ext_iff] using h⟩
  · rintro ⟨e,h⟩
    have he : e ∈ G.internal A := by
      rw [mem_internal]
      rcases h with h|h
      · rw [h]; exact ⟨x.property,y.property⟩
      · rw [h]; exact ⟨y.property,x.property⟩
    exact ⟨⟨e,he⟩,by simpa only [induced,inducedEnds,Prod.ext_iff,Subtype.ext_iff] using h⟩

def embed {X : Type*} {A B : Finset X} (h : A ⊆ B) : A ↪ B where
  toFun x := ⟨x.val,h x.property⟩
  inj' _ _ he := Subtype.ext (congrArg (fun t : B ↦ t.val) he)

theorem expand {A B : Finset V} (h : A ⊆ B) :
    Expansion (G.induced A) (G.induced B) (embed h) (embed (G.internal_mono h)) :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

def forget (A : Finset V) : G.internal A ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

theorem map_forget {A B : Finset V} (h : A ⊆ B) (S : Finset (G.internal A)) :
    (S.map (embed (G.internal_mono h))).map (G.forget B) = S.map (G.forget A) := by
  rw [map_map]
  rfl

theorem lift_labels {A : Finset V} {S : Finset E} (h : S ⊆ G.internal A) :
    ∃ R : Finset (G.internal A), R.map (G.forget A) = S := by
  refine ⟨S.attach.map (embed h),?_⟩
  rw [map_map]
  exact attach_map_val (s := S)

end BRW.Merged.Network
