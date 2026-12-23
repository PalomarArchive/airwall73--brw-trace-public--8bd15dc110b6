module

public import BRW.SimplifiedDimerRankedJoin

@[expose] public section

/-! The whole finite marked tree obtained from a named two-tree forest
and an arbitrary boundary bond, in the endpoint's original rank labels. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
namespace NamedForestInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (F : NamedForestInventory hd n)

/-- The reattached named genealogy. Its distinguished edge remembers the physical bond, even for parallel candidate connections. -/
def joined (q : F.Join) : TreeRejoin F.table F.graph F.root F.tip :=
  treeRejoinEquiv F.table F.graph F.root F.tip F.acyclic F.separate F.cover q

/-- A reattached genealogy consists exactly of the old edges and the two orientations of the selected edge. -/
theorem joined_adj (q : F.Join) (i j : Fin n) : (F.joined q).tree.Adj i j ↔ F.graph.Adj i j ∨
    (i=q.1.val ∧ j=q.2.1.val) ∨ (i=q.2.1.val ∧ j=q.1.val) := by
  change (F.graph ⊔ edge q.1.val q.2.1.val).Adj i j ↔ _
  rw [sup_adj,edge_adj]
  have ne := (F.join_nonadjacent q).1
  constructor
  · exact fun h ↦ h.imp_right And.left
  · rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl h
    · exact .inr ⟨.inl ⟨rfl,rfl⟩,ne⟩
    · exact .inr ⟨.inr ⟨rfl,rfl⟩,Ne.symm ne⟩

/-- All physical sites on existing incidence rows are preserved, even at the vertices which receive a new neighbour. -/
theorem joined_port_old (q : F.Join) (i : Fin n) (k : ℕ) (hk : k∈(F.table i).2.1) :
    ((tablePort hd (F.joinedTable q i) k).inside,(tablePort hd (F.joinedTable q i) k).outside)=
      ((tablePort hd (F.table i) k).inside,(tablePort hd (F.table i) k).outside) := by
  by_cases l : i=q.1.val
  · subst i; rw [F.joinedTable_near]; simp [addPort,tablePort,hk]
  · by_cases r : i=q.2.1.val
    · subst i; rw [F.joinedTable_far]; simp [addPort,tablePort,hk]
    · rw [F.joinedTable_other q i l r]

/-- The two new port rows read the selected lattice bond in opposite directions. -/
theorem joined_port_new (q : F.Join) :
    let l := q.1.val
    let r := q.2.1.val
    ((tablePort hd (F.joinedTable q l) r).inside,(tablePort hd (F.joinedTable q l) r).outside)=q.2.2.val ∧
      ((tablePort hd (F.joinedTable q r) l).inside,(tablePort hd (F.joinedTable q r) l).outside)=q.2.2.val.swap := by
  dsimp only
  have hl := mt (F.neighbour_mem q.1.val q.2.1.val).mp (F.join_nonadjacent q).2
  have hr := mt (F.neighbour_mem q.2.1.val q.1.val).mp (fun h ↦ (F.join_nonadjacent q).2 h.symm)
  rw [F.joinedTable_near,F.joinedTable_far]
  simp [tablePort,addPort,hl,hr,bondPorts,Prod.swap]

/-- Every physical reattachment supplies a complete named endpoint inventory. The root and hidden tip, the original public mark sets and all reciprocal port assignments are preserved. -/
def joinedInventory (q : F.Join) : NamedTreeInventory hd n where
  graph := (F.joined q).tree
  tree := (F.joined q).tree_valid
  root := F.root
  tip := F.tip
  table := F.joinedTable q
  marks i := ⟨(F.marks i).val,mem_powerset.mpr (fun _ h ↦ (F.joinedTable_labels q i _).mpr (.inl (mem_powerset.mp (F.marks i).property h)))⟩
  normalized i := by rw [F.joinedTable_base]; exact F.normalized i
  labels v k := by
    rw [F.joinedTable_labels,F.labels]
    simp_rw [F.joined_adj]
    constructor
    · rintro ((⟨w,h,eq⟩ | h | h) | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact .inl ⟨w,.inl h,eq⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl ⟨_,.inr (.inl ⟨rfl,rfl⟩),rfl⟩
      · exact .inl ⟨_,.inr (.inr ⟨rfl,rfl⟩),rfl⟩
    · rintro (⟨w,h,rfl⟩ | h | h)
      · rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inl (.inl ⟨w,h,rfl⟩)
        · exact .inr (.inl ⟨rfl,rfl⟩)
        · exact .inr (.inr ⟨rfl,rfl⟩)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))
  reciprocal i j edge := by
    let P (i j : Fin n) := ((tablePort hd (F.joinedTable q i) j).inside,(tablePort hd (F.joinedTable q i) j).outside)
    change P i j=(P j i).swap
    rcases (F.joined_adj q i j).mp edge with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (F.joined_port_old q i j ((F.neighbour_mem i j).mpr old)).trans
        ((F.reciprocal i j old).trans (congrArg Prod.swap (F.joined_port_old q j i ((F.neighbour_mem j i).mpr old.symm))).symm)
    · exact (F.joined_port_new q).1.trans ((congrArg Prod.swap (F.joined_port_new q).2).symm)
    · exact (F.joined_port_new q).2.trans ((congrArg Prod.swap (F.joined_port_new q).1).symm)

end NamedForestInventory
end BRW.Simplified.Dimer
