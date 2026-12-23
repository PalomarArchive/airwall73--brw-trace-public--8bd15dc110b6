module

public import BRW.SimplifiedDimerTreeRejoin
public import BRW.SimplifiedDimerGapSites

@[expose] public section

/-! Orient a full finite named tree after any physical reconnection.
The incoming label at a nonroot colony is its previous neighbour on the
unique rooted path. The formal exit is never a vertex of the graph. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d]

/-- A complete undirected inventory in name-rank coordinates, including one ordinary physical port at each end of every edge and the two formal incidences. -/
structure NamedTreeInventory {d : ℕ} [NeZero d] (hd : 2≤d) (n : ℕ) where
  graph : SimpleGraph (Fin n)
  tree : graph.IsTree
  root : Fin n
  tip : Fin n
  table : Fin n → Table d
  marks : (i : Fin n) → ↥(table i).2.1.powerset
  normalized : ∀ i, base (table i).1=(table i).1
  labels : ∀ (v : Fin n) (l : ℕ), l∈(table v).2.1 ↔
    (∃ w : Fin n, graph.Adj v w ∧ w.val=l) ∨ (v=root ∧ l=n) ∨ (v=tip ∧ l=n+1)
  reciprocal : ∀ i j : Fin n, graph.Adj i j →
    ((tablePort hd (table i) j).inside,(tablePort hd (table i) j).outside)=
      ((tablePort hd (table j) i).outside,(tablePort hd (table j) i).inside)

/-- Read the unique simple root path in a finite named inventory. -/
def NamedTreeInventory.path {hd : 2≤d} (T : NamedTreeInventory hd n) (i : Fin n) : T.graph.Walk T.root i :=
  (T.tree.existsUnique_path T.root i).choose

/-- The walk used to decide the new entrance is the unique simple path with those endpoints. -/
theorem NamedTreeInventory.path_unique {hd : 2≤d} (T : NamedTreeInventory hd n) (i : Fin n) :
    (T.path i).IsPath ∧ ∀ w : T.graph.Walk T.root i, w.IsPath → w=T.path i := (T.tree.existsUnique_path T.root i).choose_spec

/-- Actual entrance label after rooting the undirected tree at the formal root. -/
def NamedTreeInventory.entrance {hd : 2≤d} (T : NamedTreeInventory hd n) (i : Fin n) : ℕ :=
  if i=T.root then n else (T.path i).penultimate.val

/-- The rooted entrance is always one of the original (possibly formal) table labels. -/
theorem NamedTreeInventory.entrance_mem {hd : 2≤d} (T : NamedTreeInventory hd n) (i : Fin n) :
    T.entrance i∈(T.table i).2.1 := by
  rw [T.labels,entrance]
  split
  next h => exact .inr (.inl ⟨h,rfl⟩)
  next h => exact .inl ⟨_,((T.path i).adj_penultimate (Walk.not_nil_of_ne (Ne.symm h))).symm,rfl⟩

/-- Every real outgoing label extends the actual root path by exactly its physical tree edge. -/
theorem NamedTreeInventory.path_child {hd : 2≤d} (T : NamedTreeInventory hd n) (i k : Fin n)
    (edge : T.graph.Adj i k) (outgoing : k.val≠T.entrance i) :
    T.path k=(T.path i).concat edge ∧ T.entrance k=i.val := by
  have fresh : k∉(T.path i).support := by
    intro mem
    by_cases hr : i=T.root
    · subst i; have nil := ((T.path_unique T.root).2 Walk.nil Walk.IsPath.nil).symm
      rw [nil] at mem; exact edge.ne (by simpa using (show k=T.root from by simpa using mem).symm)
    · exact outgoing (by rw [entrance,ite_eq_right hr]; exact congrArg Fin.val (T.tree.isAcyclic.eq_penultimate_of_adj_end (T.path_unique i).1 edge mem))
  have eq := ((T.path_unique k).2 _ ((T.path_unique i).1.concat fresh edge)).symm
  have nr : k≠T.root := fun h ↦ fresh (h.symm ▸ (T.path i).start_mem_support)
  exact ⟨eq,by simp only [entrance,ite_eq_right nr,eq,Walk.penultimate_concat]⟩

/-- The full outgoing table has exactly the further-neighbour labels and, at the tip, one additional hidden formal slot. The real neighbours are distinguished by name rank even when they share a physical bond. -/
theorem NamedTreeInventory.exits_iff {hd : 2≤d} (T : NamedTreeInventory hd n) (i : Fin n) (l : ℕ) :
    l∈(T.table i).2.1.erase (T.entrance i) ↔
      (∃ w : Fin n, T.graph.Adj i w ∧ w.val=l ∧ w.val≠T.entrance i) ∨ (i=T.tip ∧ l=n+1) := by
  rw [mem_erase,T.labels]
  have bound : T.entrance i≤n := by unfold entrance; split; exact le_rfl; exact (T.path i).penultimate.isLt.le
  constructor
  · rintro ⟨hne,h | ⟨hr,hl⟩ | h⟩
    · obtain ⟨w,ha,rfl⟩ := h; exact .inl ⟨w,ha,rfl,hne⟩
    · exact (hne (by simp [entrance,hr,hl])).elim
    · exact .inr h
  · rintro (⟨w,ha,rfl,hne⟩ | ⟨h,rfl⟩)
    · exact ⟨hne,.inl ⟨w,ha,rfl⟩⟩
    · exact ⟨by omega,.inr (.inr ⟨h,rfl⟩)⟩

end BRW.Simplified.Dimer
