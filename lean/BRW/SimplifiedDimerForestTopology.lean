module

public import BRW.SimplifiedDimerChartTopology
public import BRW.SimplifiedDimerForestCharts
public import BRW.SimplifiedDimerForestPaths

@[expose] public section

/-! The physical forest of an intrinsic pair of closed rank-labelled
ordinary shapes. Its two components are distinguished by the actual
formal entrances at the two roots. -/

noncomputable section
open LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d} {x y : Site d}

/-- A finite graph with one source and exactly one predecessor for
every other vertex is a tree when each oriented edge increases depth. -/
theorem tree_of_finite_parents {α : Type} [Fintype α] (r : α) (h : α → ℕ) (out : α → α → Prop)
    (zero : h r=0) (step : ∀ {i j}, out i j → h j=h i+1)
    (parents : ∀ j≠r, ∃ i, out i j) (unique : ∀ {i j k}, out i j → out k j → i=k) :
    (SimpleGraph.fromRel out).IsTree := by
  let G := SimpleGraph.fromRel out
  have adj {i j} (u : out i j) : G.Adj i j :=
    ⟨fun e ↦ by subst j; have := step u; omega,.inl u⟩
  have reach (i : α) : G.Reachable r i := by
    induction e : h i using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases hr : i=r
      · exact hr ▸ .rfl
      · obtain ⟨j,hj⟩ := parents i hr; have := step hj
        exact (ih (h j) (by omega) j rfl).trans (adj hj).reachable
  let _ : Nonempty α := ⟨r⟩
  have conn : G.Connected := ⟨fun i j ↦ (reach i).symm.trans (reach j)⟩
  let par (j : {j : α // j≠r}) := (parents j j.property).choose
  have links (j) : out (par j) j.val := (parents j j.property).choose_spec
  let f (j : {j : α // j≠r}) : G.edgeSet := ⟨s(par j,j.val),adj (links j)⟩
  have covers (i j : α) (u : out i j) : ∃ v, (f v).val=s(i,j) := by
    have ne : j≠r := by rintro rfl; have := step u; omega
    let v : {j : α // j≠r} := ⟨j,ne⟩
    exact ⟨v,congrArg (fun a ↦ s(a,j)) (unique (links v) u)⟩
  have surj : Function.Surjective f := by
    rintro ⟨e,mem⟩
    induction e using Sym2.ind with
    | _ i j =>
      rcases (G.mem_edgeSet.mp mem).2 with u | u
      · obtain ⟨v,eq⟩ := covers i j u; exact ⟨v,Subtype.ext eq⟩
      · obtain ⟨v,eq⟩ := covers j i u; exact ⟨v,Subtype.ext (eq.trans (Sym2.eq_swap ..))⟩
  have le := Fintype.card_le_of_surjective f surj
  have card : Fintype.card {j : α // j≠r}=Fintype.card α-1 := by simp
  rw [card] at le
  have lower := conn.card_vert_le_card_edgeSet_add_one
  change G.IsTree; apply isTree_iff_connected_and_card.mpr; refine ⟨conn,?_⟩
  simp only [Nat.card_eq_fintype_card] at lower ⊢
  have := Fintype.card_pos (α := α); omega

namespace RankedForestChart
variable (C : RankedForestChart hd x y)

/-- One of the two intrinsically oriented shapes. -/
def piece : Bool → BranchShape d | false => C.left | true => C.right

/-- Source tag before computing a pooled real name rank. -/
def tagged : (s : Bool) → (C.piece s).Nodes → C.left.Nodes ⊕ C.right.Nodes
  | false,u => .inl u
  | true,u => .inr u

/-- The true pooled rank of a node in either ordinary component. -/
def rank (s : Bool) (u : (C.piece s).Nodes) : Fin C.count := C.order.symm (C.tagged s u)

/-- Read both original formals, the closed layout, and physical consistency
on either side using the same rank coordinate. -/
theorem piece_data (s : Bool) :
    (C.piece s).rankLayout (fun u ↦ (C.rank s u).val) (NamedForestInventory.formalLabel C.count s) (C.count+1) ∧
    (C.piece s).normalized ∧ (C.piece s).compatible hd ∧ IsEmpty (C.piece s).Gaps ∧
    (C.piece s).enteredAt hd (if s then y else x) ((if s then y else x)+dirVec (formalExitDir hd)) := by
  cases s
  · exact ⟨C.layout_l,C.normal_l,C.compatible_l,C.closed_l,C.entered_l⟩
  · exact ⟨C.layout_r,C.normal_r,C.compatible_r,C.closed_r,C.entered_r⟩

/-- The root node of a nonempty ordinary shape, with its inherited formal bond. -/
theorem piece_head (s : Bool) : ∃ u : (C.piece s).Nodes,
    (C.piece s).firstRank (fun v ↦ (C.rank s v).val) (C.count+1)=(C.rank s u).val ∧
    (C.piece s).nodeDepth u=0 ∧ (C.piece s).incomingRow u=NamedForestInventory.formalLabel C.count s ∧
    ((tablePort hd ((C.piece s).tableAt u) (NamedForestInventory.formalLabel C.count s)).inside,
      (tablePort hd ((C.piece s).tableAt u) (NamedForestInventory.formalLabel C.count s)).outside)=
      ((if s then y else x),(if s then y else x)+dirVec (formalExitDir hd)) := by
  have root (S : BranchShape d) (r : S.Nodes → ℕ) (ent gap : ℕ) (a b : Site d)
      (lay : S.rankLayout r ent gap) (entered : S.enteredAt hd a b) : ∃ u,
      S.firstRank r gap=r u ∧ S.nodeDepth u=0 ∧ S.incomingRow u=ent ∧
      ((tablePort hd (S.tableAt u) ent).inside,(tablePort hd (S.tableAt u) ent).outside)=(a,b) := by
    cases S with
    | vacant => exact False.elim entered
    | colony T j J ch =>
      refine ⟨none,rfl,rfl,lay.1,?_⟩
      change ((tablePort hd T ent).inside,(tablePort hd T ent).outside)=_
      rw [←lay.1]; exact Prod.ext entered.1 entered.2
  exact root _ _ _ _ _ _ (C.piece_data s).1 (C.piece_data s).2.2.2.2

/-- The root rank of the component at either formal incidence. -/
def head (s : Bool) := C.rank s (C.piece_head s).choose

/-- The side of a real rank in a complete ordinary forest. -/
def far (i : Fin C.count) : Bool := (C.order i).isRight

/-- Physical dimer rows and marks pooled in increasing name order. -/
def table (i : Fin C.count) := Sum.elim C.left.tableAt C.right.tableAt (C.order i)

/-- All original marks at the specified pooled rank. -/
def marks (i : Fin C.count) := Sum.elim C.left.marksAt C.right.marksAt (C.order i)

/-- Incoming rank or formal label at a named ordinary colony. -/
def parent (i : Fin C.count) := Sum.elim C.left.incomingRow C.right.incomingRow (C.order i)

/-- The generation within its own ordinary component. -/
def depth (i : Fin C.count) := Sum.elim C.left.nodeDepth C.right.nodeDepth (C.order i)

/-- Every real rank belongs to one of the two genuine components. -/
theorem rank_surjective (i : Fin C.count) : ∃ (s : Bool) (u : (C.piece s).Nodes), C.rank s u=i := by
  obtain ⟨u,rfl⟩ := C.order.symm.surjective i
  cases u with | inl v => exact ⟨false,v,rfl⟩ | inr v => exact ⟨true,v,rfl⟩

/-- Read a rank in either component without changing its side, table,
marks, entrance or generation. -/
theorem rank_values (s : Bool) (u : (C.piece s).Nodes) :
    C.far (C.rank s u)=s ∧ C.table (C.rank s u)=(C.piece s).tableAt u ∧ C.marks (C.rank s u)=(C.piece s).marksAt u ∧
    C.parent (C.rank s u)=(C.piece s).incomingRow u ∧ C.depth (C.rank s u)=(C.piece s).nodeDepth u := by
  cases s <;> simp only [far,table,marks,parent,depth,rank,tagged,piece,C.order.apply_symm_apply] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The two distinct source ranks have their own physical formal rows. -/
theorem head_values (s : Bool) : C.far (C.head s)=s ∧ C.depth (C.head s)=0 ∧ C.parent (C.head s)=NamedForestInventory.formalLabel C.count s ∧
    ((tablePort hd (C.table (C.head s)) (NamedForestInventory.formalLabel C.count s)).inside,
      (tablePort hd (C.table (C.head s)) (NamedForestInventory.formalLabel C.count s)).outside)=
    ((if s then y else x),(if s then y else x)+dirVec (formalExitDir hd)) := by
  let u := (C.piece_head s).choose
  have v := C.rank_values s u
  have e := (C.piece_head s).choose_spec
  refine ⟨v.1,v.2.2.2.2.trans e.2.1,v.2.2.2.1.trans e.2.2.1,?_⟩
  change ((tablePort hd (C.table (C.rank s u)) _).inside,(tablePort hd (C.table (C.rank s u)) _).outside)=_
  rw [v.2.1]; exact e.2.2.2

/-- A physical row other than the entrance is an oriented child in the same component. -/
def out (i j : Fin C.count) := j.val∈(C.table i).2.1.erase (C.parent i)

/-- Every outgoing row of a closed shape points to one real named
child, with the reversed physical bond in that child's own table. -/
theorem outbound (i : Fin C.count) (k : ℕ) (mem : k∈(C.table i).2.1.erase (C.parent i)) :
    ∃ j : Fin C.count, j.val=k ∧ C.far j=C.far i ∧ C.parent j=i.val ∧ C.depth j=C.depth i+1 ∧
      ((tablePort hd (C.table i) k).inside,(tablePort hd (C.table i) k).outside)=
      ((tablePort hd (C.table j) i).outside,(tablePort hd (C.table j) i).inside) := by
  obtain ⟨s,u,rfl⟩ := C.rank_surjective i
  have v := C.rank_values s u
  rw [v.2.1,v.2.2.2.1] at mem
  rcases (C.piece s).outgoing_target hd _ _ _ (C.piece_data s).1 (C.piece_data s).2.2.1 u k mem with ⟨w,idx,p,h,b⟩ | ⟨g,_⟩
  · have a := C.rank_values s w
    exact ⟨C.rank s w,idx,a.1.trans v.1.symm,a.2.2.2.1.trans p,a.2.2.2.2.trans (h.trans (congrArg Nat.succ v.2.2.2.2.symm)),by rw [a.2.1,v.2.1]; exact b⟩
  · exact ((C.piece_data s).2.2.2.1.false g).elim

/-- Side, generation and reciprocal named row of any real child. -/
theorem out_info {i j : Fin C.count} (h : C.out i j) :
    C.far j=C.far i ∧ C.parent j=i.val ∧ C.depth j=C.depth i+1 ∧
    ((tablePort hd (C.table i) j).inside,(tablePort hd (C.table i) j).outside)=((tablePort hd (C.table j) i).outside,(tablePort hd (C.table j) i).inside) := by
  obtain ⟨k,e,side,p,lev,b⟩ := C.outbound i j h
  obtain rfl : k=j := Fin.ext e
  exact ⟨side,p,lev,b⟩

/-- Each rank is its own component's root or has one incoming edge
from a real predecessor in that same component. -/
theorem source_or_parent (j : Fin C.count) : j=C.head (C.far j) ∨ ∃ i, C.out i j := by
  obtain ⟨s,u,rfl⟩ := C.rank_surjective j
  have v := C.rank_values s u
  rcases (C.piece s).node_origin _ _ _ (C.piece_data s).1 u with ⟨_,_,head⟩ | ⟨w,mem,_,_⟩
  · exact .inl (by rw [v.1]; exact Fin.ext (head.symm.trans (C.piece_head s).choose_spec.1))
  · exact .inr ⟨C.rank s w,by unfold out; rw [(C.rank_values s w).2.1,(C.rank_values s w).2.2.2.1]; exact mem⟩

/-- The physical marked forest graph on its original pooled name ranks. -/
def graph := SimpleGraph.fromRel C.out

/-- Adjacency keeps the component and is an actual oriented row in one direction. -/
theorem adj_iff (i j : Fin C.count) : C.graph.Adj i j ↔ C.out i j ∨ C.out j i := by
  refine ⟨fun h ↦ h.2,fun h ↦ ⟨?_,h⟩⟩
  rintro rfl; have := (C.out_info (h.elim id id)).2.2.1; omega

/-- Reachable ranks belong to the same rooted ordinary component. -/
theorem reach_side {i j : Fin C.count} (r : C.graph.Reachable i j) : C.far i=C.far j := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => rfl
  | tail _ h ih => exact ih.trans (((C.adj_iff ..).mp h).elim (fun a ↦ (C.out_info a).1.symm) (fun a ↦ (C.out_info a).1))

/-- Every actual rank is reached from its own formal root by surviving edges. -/
theorem head_reaches (i : Fin C.count) : C.graph.Reachable (C.head (C.far i)) i := by
  induction e : C.depth i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rcases C.source_or_parent i with eq|⟨j,edge⟩
    · exact eq ▸ SimpleGraph.Reachable.rfl
    · have v := C.out_info edge; have := v.2.2.1
      rw [v.1]; exact (ih (C.depth j) (by omega) j rfl).trans (((C.adj_iff ..).mpr (.inl edge)).reachable)

/-- The graph obtained from both intrinsic shapes is acyclic. Adding one
auxiliary root-to-root graph edge gives a graded tree; removing it leaves
exactly the two original components. -/
theorem graph_acyclic : C.graph.IsAcyclic := by
  let r := C.head false
  let t := C.head true
  let h (i) := (if C.far i then 1 else 0)+C.depth i
  let E (i j : Fin C.count) := C.out i j ∨ (i=r ∧ j=t)
  have depth (i j) (a : C.out i j) : h j=h i+1 := by
    have v := C.out_info a; simp only [h,v.1,v.2.2.1]; omega
  have noTip (i) (a : C.out i t) : False := by have := (C.out_info a).2.2.1; have ht : C.depth t=0 := (C.head_values true).2.1; omega
  have tree := tree_of_finite_parents r h E (by simp [h,r,(C.head_values false).1,(C.head_values false).2.1])
    (fun {i j} a ↦ a.elim (depth i j) (fun ⟨hi,hj⟩ ↦ by simp [h,hi,hj,r,t,(C.head_values false).1,(C.head_values true).1,
      (C.head_values false).2.1,(C.head_values true).2.1]))
    (fun j ne ↦ by
      rcases C.source_or_parent j with e|⟨i,par⟩
      · cases s : C.far j
        · exact (ne (e.trans (congrArg C.head s))).elim
        · exact ⟨r,.inr ⟨rfl,e.trans (congrArg C.head s)⟩⟩
      · exact ⟨i,.inl par⟩)
    (fun {i j k} a b ↦ by
      rcases a with a|⟨rfl,rfl⟩ <;> rcases b with b|⟨h₁,h₂⟩
      · exact Fin.ext ((C.out_info a).2.1.symm.trans (C.out_info b).2.1)
      · exact (noTip _ (h₂ ▸ a)).elim
      · exact (noTip _ b).elim
      · exact h₁.symm)
  have sub : C.graph ≤ SimpleGraph.fromRel E := by
    intro i j a; exact ⟨a.1,a.2.imp Or.inl Or.inl⟩
  exact tree.isAcyclic.anti sub

end RankedForestChart
end BRW.Simplified.Dimer
