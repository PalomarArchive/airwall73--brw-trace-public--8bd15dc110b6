module

public import BRW.SimplifiedDimerChartTopology
public import BRW.SimplifiedDimerGraphPairing

@[expose] public section

/-! Reconstruct the undirected finite physical tree from every intrinsic
marked endpoint chart, including the two possibly coincident owners of
the formal rows. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d}

namespace RankedChart
variable (C : RankedChart hd)

/-- All physical rows at a given real name rank. -/
def rows (i : Fin C.count) := C.shape.tableAt (C.order i)

/-- The incoming label at this originally oriented real node. -/
def parentLabel (i : Fin C.count) := C.shape.incomingRow (C.order i)

/-- The generation of this real name in the contracted finite tree. -/
def generation (i : Fin C.count) := C.shape.nodeDepth (C.order i)

/-- A real outgoing port at the near end, with the child's actual name rank. -/
def childRow (i j : Fin C.count) := j.val∈(C.rows i).2.1.erase (C.parentLabel i)

/-- The first rank is the root and its incoming physical port is the prescribed
formal entrance. The chart cannot have only a single vacancy. -/
theorem root_info :
    ∃ i : Fin C.count, C.shape.firstRank (fun u ↦ (C.order.symm u).val) (C.count+1)=i.val ∧
      C.generation i=0 ∧ C.parentLabel i=C.count ∧
      ((tablePort hd (C.rows i) C.count).inside,(tablePort hd (C.rows i) C.count).outside)=(0,(formalRootPort hd).outside) := by
  rcases C with ⟨S,n,en,g,one,entered,normal,consistent,layout⟩
  cases S with
  | vacant => exact False.elim entered
  | colony T j J ch =>
    let S := BranchShape.colony T j J ch
    have he : en (en.symm (none : S.Nodes))=none := en.apply_symm_apply _
    refine ⟨en.symm none,rfl,?_,?_,?_⟩
    · change (BranchShape.colony T j J ch).nodeDepth (en (en.symm none))=0
      exact congrArg S.nodeDepth he
    · change (BranchShape.colony T j J ch).incomingRow (en (en.symm none))=n
      exact (congrArg S.incomingRow he).trans layout.1
    · let bond (u : S.Nodes) (k : ℕ) := ((tablePort hd (S.tableAt u) k).inside,(tablePort hd (S.tableAt u) k).outside)
      exact (congrArg₂ bond he layout.1.symm).trans (Prod.ext entered.1 entered.2)

/-- The unique real rank at the formal entrance. -/
def rootRank := C.root_info.choose

/-- The unique formal gap has a real owner and an oriented physical row. -/
theorem tip_info : ∃ i : Fin C.count, C.shape.gapOwner C.gap=some (C.order i) ∧
    C.count+1∈(C.rows i).2.1.erase (C.parentLabel i) ∧ ∀ xy, C.shape.gapBond hd xy C.gap=
      ((tablePort hd (C.rows i) (C.count+1)).inside,(tablePort hd (C.rows i) (C.count+1)).outside) := by
  rcases C.shape.gap_row hd _ _ _ C.layout C.gap with ⟨_,h,_⟩ | ⟨v,own,mem,bond⟩
  · have eq := C.root_info.choose_spec.1.symm.trans h
    have := C.rootRank.isLt
    change C.rootRank.val=C.count+1 at eq; omega
  · obtain ⟨i,rfl⟩ := C.order.surjective v
    exact ⟨i,own,mem,bond⟩

/-- The real name that owns the hidden formal exit. -/
def tipRank := C.tip_info.choose

/-- A real outgoing label is the child's incoming physical bond in the
opposite direction. In particular it increases generation strictly. -/
theorem child_info {i j} (out : C.childRow i j) : C.parentLabel j=i.val ∧ C.generation j=C.generation i+1 ∧
    ((tablePort hd (C.rows i) j).inside,(tablePort hd (C.rows i) j).outside)=
      ((tablePort hd (C.rows j) i).outside,(tablePort hd (C.rows j) i).inside) := by
  obtain ⟨w,idx,par,level,bond⟩ | ⟨g,idx,_,_⟩ := C.shape.outgoing_target hd _ _ _ C.layout C.consistent (C.order i) j out
  · have e : C.order.symm w=j := Fin.ext idx
    have wj : w=C.order j := (C.order.symm_apply_eq.mp e)
    subst w
    simpa only [parentLabel,generation,rows,C.order.symm_apply_apply] using And.intro par (And.intro level bond)
  · have := j.isLt; omega

/-- Every nonroot rank has a real parent in these same physical rows. -/
theorem parent_exists {j : Fin C.count} (ne : j≠C.rootRank) : ∃ i, C.childRow i j := by
  rcases C.shape.node_origin _ _ _ C.layout (C.order j) with ⟨_,_,a⟩ | ⟨v,mem,_,_⟩
  · apply False.elim; apply ne; apply Fin.ext
    exact (C.order.symm_apply_apply j) ▸ a.symm.trans C.root_info.choose_spec.1
  · obtain ⟨i,rfl⟩ := C.order.surjective v
    exact ⟨i,by unfold childRow rows parentLabel; simpa only [C.order.symm_apply_apply] using mem⟩

/-- The undirected graph read from the outgoing ranks of this whole shape. -/
def physicalGraph : SimpleGraph (Fin C.count) where
  Adj i j := C.childRow i j ∨ C.childRow j i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by have hg := (C.child_info (h.elim id id)).2.1; omega⟩

/-- The ranked physical graph is a tree. Each nonroot rank supplies its
one incoming edge; descending generation reaches the formal root. -/
theorem physicalGraph_isTree : C.physicalGraph.IsTree := by
  let G := C.physicalGraph
  have reach (i : Fin C.count) : G.Reachable C.rootRank i := by
    induction e : C.generation i using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases hi : i=C.rootRank
      · exact hi ▸ .rfl
      · obtain ⟨j,hj⟩ := C.parent_exists hi
        have hlev := (C.child_info hj).2.1
        exact (ih (C.generation j) (by omega) j rfl).trans (show G.Adj j i from .inl hj).reachable
  let _ : Nonempty (Fin C.count) := ⟨C.rootRank⟩
  have conn : G.Connected := ⟨fun i j ↦ (reach i).symm.trans (reach j)⟩
  let parent (j : {j : Fin C.count // j≠C.rootRank}) := (C.parent_exists j.property).choose
  have links (j) : C.childRow (parent j) j.val := (C.parent_exists j.property).choose_spec
  let edgeOf (j : {j : Fin C.count // j≠C.rootRank}) : G.edgeSet := ⟨s(parent j,j.val),show G.Adj _ _ from .inl (links j)⟩
  have covers (i j : Fin C.count) (h : C.childRow i j) : ∃ u, (edgeOf u).val=s(i,j) := by
    have ne : j≠C.rootRank := by
      rintro rfl
      have hl := (C.child_info h).2.1
      have hz : C.generation C.rootRank=0 := C.root_info.choose_spec.2.1
      omega
    let u : {j : Fin C.count // j≠C.rootRank} := ⟨j,ne⟩
    have eq : parent u=i := Fin.ext ((C.child_info (links u)).1.symm.trans (C.child_info h).1)
    exact ⟨u,congrArg (fun a ↦ s(a,j)) eq⟩
  have surj : Function.Surjective edgeOf := by
    rintro ⟨e,mem⟩
    induction e using Sym2.ind with
    | _ i j =>
      rcases (show C.childRow i j ∨ C.childRow j i from mem) with h | h
      · obtain ⟨u,eq⟩ := covers i j h; exact ⟨u,Subtype.ext eq⟩
      · obtain ⟨u,eq⟩ := covers j i h; exact ⟨u,Subtype.ext (eq.trans (Sym2.eq_swap ..))⟩
  have le := Fintype.card_le_of_surjective edgeOf surj
  have sc : Fintype.card {j : Fin C.count // j≠C.rootRank}=C.count-1 := by
    simp
  rw [sc] at le
  have lower := conn.card_vert_le_card_edgeSet_add_one
  change G.IsTree
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at lower ⊢
  have := C.rootRank.isLt
  omega

/-- Every row on a chart is exactly one real neighbour rank or the
designated root/exit row. These alternatives account for every port. -/
theorem row_labels (i : Fin C.count) (k : ℕ) :
    k∈(C.rows i).2.1 ↔ (∃ j : Fin C.count, C.physicalGraph.Adj i j ∧ j.val=k) ∨
      (i=C.rootRank ∧ k=C.count) ∨ (i=C.tipRank ∧ k=C.count+1) := by
  have inc : C.parentLabel i∈(C.rows i).2.1 := (C.shape.node_table_valid C.normal (C.order i)).2.2
  have rootIn : C.parentLabel C.rootRank=C.count := C.root_info.choose_spec.2.2.1
  have tipIn : C.count+1∈(C.rows C.tipRank).2.1.erase (C.parentLabel C.tipRank) := C.tip_info.choose_spec.2.1
  constructor
  · intro mem
    by_cases hi : k=C.parentLabel i
    · by_cases ir : i=C.rootRank
      · exact .inr (.inl ⟨ir,hi.trans (ir.symm ▸ rootIn)⟩)
      · obtain ⟨j,out⟩ := C.parent_exists ir
        exact .inl ⟨j,.inr out,(hi.trans (C.child_info out).1).symm⟩
    · have out := mem_erase.mpr ⟨hi,mem⟩
      rcases C.shape.outgoing_target hd _ _ _ C.layout C.consistent (C.order i) k out with ⟨w,rank,_,_,_⟩ | ⟨g,rank,own,_⟩
      · exact .inl ⟨C.order.symm w,.inl (by unfold childRow; rw [rank]; exact out),rank⟩
      · rw [C.only_gap g,C.tip_info.choose_spec.1] at own
        exact .inr (.inr ⟨(C.order.injective (Option.some.inj own)).symm,rank⟩)
  · rintro (⟨j,(out | out),rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (mem_erase.mp out).2
    · exact (C.child_info out).1 ▸ inc
    · exact rootIn ▸ inc
    · exact (mem_erase.mp tipIn).2

/-- Reconstruct the entire named undirected tree rather than specifying
a compatible inventory as an additional hypothesis. -/
def inventory : NamedTreeInventory hd C.count where
  graph := C.physicalGraph
  tree := C.physicalGraph_isTree
  root := C.rootRank
  tip := C.tipRank
  table := C.rows
  marks i := ⟨C.shape.marksAt (C.order i),mem_powerset.mpr (C.shape.node_table_valid C.normal _).2.1⟩
  normalized i := (C.shape.node_table_valid C.normal _).1
  labels := C.row_labels
  reciprocal i j adj := by
    rcases adj with h | h
    · exact (C.child_info h).2.2
    · exact (congrArg Prod.swap (C.child_info h).2.2).symm

/-- Reading a complete chart as an inventory and orienting the latter
again at its true formal root recovers the original chart. -/
theorem inventory_chart :
    C.inventory.chart C.root_info.choose_spec.2.2.2=C := by
  apply RankedChart.shape_injective hd
  let T := C.inventory
  let b := T.build T.root
  let rank (u : b.shape.Nodes) := (b.nodes u).val
  have ent : T.entrance T.root=C.count := by simp [NamedTreeInventory.entrance]
  have lay : b.shape.rankLayout (fun u ↦ (rank u).val) C.count (C.count+1) := by simpa only [ent] using b.layout
  exact b.shape.eq_of_ranked_rows C.shape rank C.order.symm T.table (fun i ↦ (T.marks i).val) C.count
    lay C.layout (b.rootRank.trans C.root_info.choose_spec.1.symm) (fun u ↦ ⟨b.tables u,b.marked u⟩)
    (fun u ↦ ⟨(congrArg C.shape.tableAt (C.order.apply_symm_apply u)).symm,(congrArg C.shape.marksAt (C.order.apply_symm_apply u)).symm⟩)

end RankedChart
end BRW.Simplified.Dimer
