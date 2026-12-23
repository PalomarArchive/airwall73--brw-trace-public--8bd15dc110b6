module

public import BRW.SimplifiedDimerTreeEntrance

@[expose] public section

/-! Reconnect a two-component forest at the actual neighbour-name ranks.
Both formal ports and every surviving incidence keep their labels. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- A residual named forest with two formal entrances. Its real port labels are the ranks of neighbours, on both components, with a physical bond at each incidence. -/
structure NamedForestInventory {d : ℕ} [NeZero d] (hd : 2≤d) (n : ℕ) where
  graph : SimpleGraph (Fin n)
  acyclic : graph.IsAcyclic
  root : Fin n
  tip : Fin n
  separate : ¬graph.Reachable root tip
  cover : ∀ v, graph.Reachable root v ∨ graph.Reachable tip v
  table : Fin n → Table d
  marks : (i : Fin n) → ↥(table i).2.1.powerset
  normalized : ∀ i, base (table i).1=(table i).1
  labels : ∀ (v : Fin n) (l : ℕ), l∈(table v).2.1 ↔
    (∃ w : Fin n, graph.Adj v w ∧ w.val=l) ∨ (v=root ∧ l=n) ∨ (v=tip ∧ l=n+1)
  reciprocal : ∀ i j : Fin n, graph.Adj i j →
    ((tablePort hd (table i) j).inside,(tablePort hd (table i) j).outside)=
      ((tablePort hd (table j) i).outside,(tablePort hd (table j) i).inside)

namespace NamedForestInventory
variable {hd : 2≤d} (F : NamedForestInventory hd n)

/-- A candidate is a particular lattice bond between named colonies in different connected components. -/
abbrev Join := BoundaryJoin F.table (cutIndices F.graph F.root)

/-- The two ranks used by a candidate are different and are not already neighbours in the residual forest. -/
theorem join_nonadjacent (q : F.Join) : q.1.val≠q.2.1.val ∧ ¬F.graph.Adj q.1.val q.2.1.val := by
  have rootNear : F.graph.Reachable F.root q.1.val := (mem_filter.mp q.1.property).2
  have noFar : ¬F.graph.Reachable F.root q.2.1.val := fun h ↦ (mem_sdiff.mp q.2.1.property).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨fun e ↦ noFar (e ▸ rootNear),fun a ↦ noFar (rootNear.trans a.reachable)⟩

/-- At a real vertex the presence of another real rank is precisely their adjacency; neither formal label collides with a real rank. -/
theorem neighbour_mem (i j : Fin n) : j.val∈(F.table i).2.1 ↔ F.graph.Adj i j := by
  rw [F.labels]
  constructor
  · rintro (⟨k,h,eq⟩ | h | h)
    · exact (show k=j from Fin.ext eq) ▸ h
    · exact (j.isLt.ne h.2).elim
    · have := j.isLt; have := h.2; omega
  · intro h; exact .inl ⟨j,h,rfl⟩

/-- The complete physical tables after a genuine join use the opposite neighbour's rank at each newly added port. -/
def joinedTable (q : F.Join) (v : Fin n) : Table d :=
  let l := q.1.val
  let r := q.2.1.val
  let P := bondPorts (F.normalized l) (F.normalized r) q.2.2.property
  if v=l then addPort (F.table l) r.val P.1 else if v=r then addPort (F.table r) l.val P.2 else F.table v

/-- At the near endpoint the whole new table is obtained by adding the forward port. -/
theorem joinedTable_near (q : F.Join) : F.joinedTable q q.1.val=addPort (F.table q.1.val) q.2.1.val.val
    (bondPorts (F.normalized _) (F.normalized _) q.2.2.property).1 := by simp [joinedTable]

/-- At the far endpoint the whole new table is obtained by adding the reverse port. -/
theorem joinedTable_far (q : F.Join) : F.joinedTable q q.2.1.val=addPort (F.table q.2.1.val) q.1.val.val
    (bondPorts (F.normalized _) (F.normalized _) q.2.2.property).2 := by simp [joinedTable,Ne.symm (F.join_nonadjacent q).1]

/-- All rows away from the new edge agree as whole tables with their original physical port assignments. -/
theorem joinedTable_other (q : F.Join) (i : Fin n) (hl : i≠q.1.val) (hr : i≠q.2.1.val) :
    F.joinedTable q i=F.table i := by simp [joinedTable,hl,hr]

/-- A real port keeps its rank across all reattachments, including the ranks of previously marked neighbours. -/
theorem joinedTable_labels (q : F.Join) (v : Fin n) (k : ℕ) : k∈(F.joinedTable q v).2.1 ↔
    k∈(F.table v).2.1 ∨ (v=q.1.val ∧ k=q.2.1.val.val) ∨ (v=q.2.1.val ∧ k=q.1.val.val) := by
  have ne := (F.join_nonadjacent q).1
  by_cases hl : v=q.1.val
  · subst v
    rw [F.joinedTable_near]; change k∈insert _ _ ↔ _
    simp [ne,or_comm]
  · by_cases hr : v=q.2.1.val
    · subst v; rw [F.joinedTable_far]; change k∈insert _ _ ↔ _; simp [hl,or_comm]
    · rw [F.joinedTable_other q v hl hr]; simp [hl,hr]

/-- Reconnecting with neighbour ranks leaves the physical dimer of every named vertex unchanged. -/
theorem joinedTable_base (q : F.Join) (i : Fin n) : (F.joinedTable q i).1=(F.table i).1 := by
  by_cases l : i=q.1.val
  · subst i; simp [joinedTable,addPort]
  · by_cases r : i=q.2.1.val
    · subst i; simp [joinedTable,l,addPort]
    · simp [joinedTable,l,r]

/-- The native product density acquires exactly two unmarked factors for a physical join in the name-rank coordinates of the original endpoint. -/
theorem ranked_join_mass (p : CriticalOffspring) (q : F.Join) :
    2*(d:ℝ≥0∞)*(∏ i, markedFactor p hd (F.joinedTable q i) (F.marks i).val)=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∏ i, markedFactor p hd (F.table i) (F.marks i).val := by
  let l := q.1.val
  let r := q.2.1.val
  have ne : r≠l := Ne.symm (F.join_nonadjacent q).1
  have a := (F.join_nonadjacent q).2
  have freshL := mt (F.neighbour_mem l r).mp a
  have freshR := mt (F.neighbour_mem r l).mp (fun h ↦ a h.symm)
  have sub i := mem_powerset.mp (F.marks i).property
  have eq (i : Fin n) : markedFactor p hd (F.joinedTable q i) (F.marks i).val=markedFactor p hd (F.table i) (F.marks i).val *
      ((if i=l then (epsilon p d:ℝ≥0∞) else 1)*(if i=r then (epsilon p d:ℝ≥0∞) else 1)) := by
    by_cases hl : i=l
    · subst i; simp [joinedTable,l,r,ne.symm,markedFactor_addPort,show q.2.1.val.val∉(F.table q.1.val).2.1 from freshL,sub]
    · by_cases hr : i=r
      · subst i; simp [joinedTable,show r≠q.1.val from ne,l,r,markedFactor_addPort,show q.1.val.val∉(F.table q.2.1.val).2.1 from freshR,sub]
      · simp [joinedTable,show i≠q.1.val from hl,show i≠q.2.1.val from hr,hl,hr]
  simp_rw [eq]
  rw [prod_mul_distrib,prod_mul_distrib]
  simp [pow_two]; ac_rfl

end NamedForestInventory
end BRW.Simplified.Dimer
