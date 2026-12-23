module

public import BRW.MergedForestCuts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Dec23 §1.3. Forget edge labels only after accounting for loops and
parallel edges. The bridge definition of a forest then agrees exactly
with ordinary absence of cycles in the underlying simple graph. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def pair (e : E) : Sym2 V := s((G.ends e).1,(G.ends e).2)

def underlying (F : Finset E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.Joined F x y
  symm := by
    constructor
    rintro x y ⟨hne,e,he,h⟩
    exact ⟨hne.symm,e,he,h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem underlying_adj (F : Finset E) (x y : V) :
    (G.underlying F).Adj x y ↔ x ≠ y ∧ ∃ e ∈ F, G.pair e = s(x,y) := by
  change x ≠ y ∧ G.Joined F x y ↔ _
  simp only [Joined,pair,Sym2.eq_iff,Prod.ext_iff]

theorem same_graph (F : Finset E) (x y : V) :
    G.Same F x y ↔ (G.underlying F).Reachable x y := by
  rw [G.same_iff]
  constructor
  · intro h
    induction h with
    | refl => exact Reachable.rfl
    | @tail u v _ hv ih =>
      by_cases he : u = v
      · exact he ▸ ih
      · exact ih.trans (Adj.reachable (show (G.underlying F).Adj u v from ⟨he,hv⟩))
  · rw [reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h.2

def SimpleLabels (F : Finset E) :=
  (∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2) ∧ Set.InjOn G.pair (F : Set E)

variable {G} {F : Finset E}

theorem Forest.labels (h : G.Forest F) : G.SimpleLabels F := by
  constructor
  · intro e he heq
    exact h e he (heq ▸ Same.refl _)
  · intro e he f hf heq
    by_contra hn
    have hh : G.Same (F.erase e) (G.ends f).1 (G.ends f).2 :=
      same_ends (mem_erase.mpr ⟨Ne.symm hn,hf⟩)
    apply h e he
    rcases Sym2.eq_iff.mp heq with h|h
    · rw [h.1,h.2]; exact hh
    · rw [h.1,h.2]; exact hh.symm

theorem SimpleLabels.erase (h : G.SimpleLabels F) {e : E} (he : e ∈ F) :
    G.underlying (F.erase e) = (G.underlying F).deleteEdges {G.pair e} := by
  ext x y
  rw [deleteEdges_adj,underlying_adj,underlying_adj]
  constructor
  · rintro ⟨hxy,a,ha,hp⟩
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact ⟨⟨hxy,a,ha,hp⟩,fun hn ↦ hne (h.2 ha he (hp.trans hn))⟩
  · rintro ⟨⟨hxy,a,ha,hp⟩,hne⟩
    exact ⟨hxy,a,mem_erase.mpr ⟨fun heq ↦ hne (hp.symm.trans (congrArg G.pair heq)),ha⟩,hp⟩

theorem forest_iff (G : Network V E) (F : Finset E) :
    G.Forest F ↔ G.SimpleLabels F ∧ (G.underlying F).IsAcyclic := by
  constructor
  · intro h
    refine ⟨h.labels,isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
    intro u v ha
    obtain ⟨_,e,he,hp⟩ := (G.underlying_adj F u v).mp ha
    rw [← hp]
    have hh := h e he
    rw [G.same_graph,h.labels.erase he,pair] at hh
    exact isBridge_iff.mpr hh
  · rintro ⟨hl,h⟩ e he
    have ha := (G.underlying_adj F _ _).mpr ⟨hl.1 e he,e,he,rfl⟩
    rw [G.same_graph,hl.erase he,pair]
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h ha)

theorem tree_iff [Nonempty V] (G : Network V E) (T : Finset E) :
    G.Tree T ↔ G.SimpleLabels T ∧ (G.underlying T).IsTree := by
  rw [Tree,forest_iff]
  constructor
  · exact fun ⟨hs,hl,ha⟩ ↦ ⟨hl,⟨⟨fun x y ↦ (G.same_graph T x y).mp (hs x y)⟩,ha⟩⟩
  · exact fun ⟨hl,ht⟩ ↦ ⟨fun x y ↦ (G.same_graph ..).mpr (ht.connected x y),hl,ht.isAcyclic⟩

end BRW.Merged.Network
