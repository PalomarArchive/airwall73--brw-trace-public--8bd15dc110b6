module

public import BRW.MergedForestGraph
public import BRW.MergedForestExchange

@[expose] public section

/-! Dec23 §1.3. A path edge from the forest count is exactly a label
used by the unique simple path. This equivalence includes every label
of the ambient graph, even an unused edge parallel to one of the tree. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace BRW.Merged.Network
variable {V E : Type*} {G : Network V E} {T : Finset E} {o z : V}

theorem Tree.path_iff (hT : G.Tree T) {q : (G.underlying T).Walk o z}
    (hq : q.IsPath) (e : E) :
    G.PathEdge T o z e ↔ e ∈ T ∧ G.pair e ∈ q.edges := by
  let : Nonempty V := ⟨o⟩
  have ht := ((tree_iff G T).mp hT).2
  have he (he : e ∈ T) : G.Same (T.erase e) o z ↔ G.pair e ∉ q.edges := by
    rw [same_graph,hT.2.labels.erase he,pair,reachable_deleteEdges_iff_exists_walk]
    constructor
    · rintro ⟨p,hp⟩ hq'
      have he : p.toPath.val = q :=
        (ht.existsUnique_path o z).unique p.toPath.property hq
      exact hp (p.edges_toPath_subset_edges (he.symm ▸ hq'))
    · exact fun h ↦ ⟨q,h⟩
  by_cases hm : e ∈ T
  · rw [PathEdge,he hm,not_not]
  · simp [PathEdge,hm]

theorem Tree.unique_path (hT : G.Tree T) (x y : V) :
    ∃! q : (G.underlying T).Walk x y, q.IsPath ∧
      ∀ e, G.PathEdge T x y e ↔ e ∈ T ∧ G.pair e ∈ q.edges := by
  let : Nonempty V := ⟨x⟩
  obtain ⟨q,hq,hu⟩ := ((tree_iff G T).mp hT).2.existsUnique_path x y
  exact ⟨q,⟨hq,hT.path_iff hq⟩,fun _ hp ↦ hu _ hp.1⟩

theorem Tree.edge_side [Fintype V] (hT : G.Tree T) {q : (G.underlying T).Walk o z}
    (hq : q.IsPath) {e : E} (he : e ∈ T) (hm : G.pair e ∈ q.edges) :
    z ∉ G.side (T.erase e) o ∧ ∀ x, x ∈ G.side (T.erase e) o ↔
      ((G.underlying T).deleteEdges {G.pair e}).Reachable o x := by
  refine ⟨fun hz ↦ ((hT.path_iff hq e).mpr ⟨he,hm⟩).2 ((mem_side ..).mp hz),fun x ↦ ?_⟩
  rw [mem_side,same_graph,hT.2.labels.erase he]

end BRW.Merged.Network
