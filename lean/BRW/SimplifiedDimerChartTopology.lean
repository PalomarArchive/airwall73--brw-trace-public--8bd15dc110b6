module

public import BRW.SimplifiedDimerEndpointLayout

@[expose] public section

/-! Read the parent row, the real children and the owner of the formal
gap directly from an intrinsic rank-labelled endpoint shape. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- Incoming port at a real colony of an ordered shape. -/
def BranchShape.incomingRow : (S : BranchShape d) → S.Nodes → ℕ
  | .vacant,v => nomatch v
  | .colony _ j _ _,none => j.val
  | .colony _ _ _ ch,some ⟨i,v⟩ => (ch i).incomingRow v

/-- Number of real colony edges from the root to the specified colony. -/
def BranchShape.nodeDepth : (S : BranchShape d) → S.Nodes → ℕ
  | .vacant,v => nomatch v
  | .colony _ _ _ _,none => 0
  | .colony _ _ _ ch,some ⟨i,v⟩ => (ch i).nodeDepth v+1

/-- Read the real owner of a vacant port. A branch consisting only of
the vacancy has its owner outside that branch. -/
def BranchShape.gapOwner : (S : BranchShape d) → S.Gaps → Option S.Nodes
  | .vacant,_ => none
  | .colony _ _ _ ch,⟨i,g⟩ =>
    some (((ch i).gapOwner g).map (fun v ↦ ⟨i,v⟩))

/-- Every real node is at the root or has an actual outgoing incidence
at a parent one generation earlier. This also determines its incoming
neighbour name, independently of physical bond multiplicities. -/
theorem BranchShape.node_origin (S : BranchShape d) (r : S.Nodes → ℕ) (entrance gap : ℕ)
    (h : S.rankLayout r entrance gap) (v : S.Nodes) :
    (S.nodeDepth v=0 ∧ S.incomingRow v=entrance ∧ S.firstRank r gap=r v) ∨
    ∃ w, r v∈(S.tableAt w).2.1.erase (S.incomingRow w) ∧ S.incomingRow v=r w ∧ S.nodeDepth v=S.nodeDepth w+1 := by
  induction S generalizing entrance with
  | vacant => exact Empty.elim v
  | colony T j J ch ih =>
    cases v with
    | none => exact .inl ⟨rfl,h.1,rfl⟩
    | some z =>
      rcases z with ⟨i,v⟩
      rcases ih i (fun u ↦ r (some ⟨i,u⟩)) (r none) (h.2 i).2 v with hv | ⟨w,hr,he,hl⟩
      · exact .inr ⟨none,((h.2 i).1.trans hv.2.2) ▸ i.property,hv.2.1,congrArg Nat.succ hv.1⟩
      · exact .inr ⟨some ⟨i,w⟩,hr,he,congrArg Nat.succ hl⟩

/-- A mark refers to an existing row and the table of every real colony
retains its normalized physical dimer. -/
theorem BranchShape.node_table_valid (S : BranchShape d) (normal : S.normalized) (v : S.Nodes) :
    base (S.tableAt v).1=(S.tableAt v).1 ∧ S.marksAt v⊆(S.tableAt v).2.1 ∧ S.incomingRow v∈(S.tableAt v).2.1 := by
  induction S with
  | vacant => exact Empty.elim v
  | colony T j J ch ih =>
    cases v with
    | none => exact ⟨normal.1,mem_powerset.mp J.property,j.property⟩
    | some q => exact ih q.1 (normal.2 q.1) q.2

/-- At a child branch the specified outgoing row either ends in the
vacancy or reaches a real child at precisely the reversed physical port. -/
theorem BranchShape.first_port (hd : 2≤d) {b : Site d} (P : Port b) (S : BranchShape d)
    (r : S.Nodes → ℕ) (parent gap : ℕ) (layout : S.rankLayout r parent gap) (bond : S.accepts P hd) :
    (∃ v, S.firstRank r gap=r v ∧ S.incomingRow v=parent ∧ S.nodeDepth v=0 ∧
      ((tablePort hd (S.tableAt v) parent).outside,(tablePort hd (S.tableAt v) parent).inside)=(P.inside,P.outside)) ∨
    (∃ g, S.firstRank r gap=gap ∧ S.gapOwner g=none ∧ ∀ xy, S.gapBond hd xy g=xy) := by
  cases S with
  | vacant => exact .inr ⟨(),rfl,rfl,fun _ ↦ rfl⟩
  | colony T j J ch =>
    refine .inl ⟨none,rfl,layout.1,rfl,?_⟩
    change ((tablePort hd T parent).outside,(tablePort hd T parent).inside)=_
    rw [← layout.1]
    exact Prod.ext bond.2 bond.1

/-- Resolve an arbitrary outgoing row on an intrinsic chart, with its
orientation and depth. At the hidden slot the physical bond is read
from the parent even though the terminal step was never sampled. -/
theorem BranchShape.outgoing_target (hd : 2≤d) (S : BranchShape d) (r : S.Nodes → ℕ) (entrance gap : ℕ)
    (layout : S.rankLayout r entrance gap) (ok : S.compatible hd) (v : S.Nodes) (k : ℕ)
    (hk : k∈(S.tableAt v).2.1.erase (S.incomingRow v)) :
    let p := tablePort hd (S.tableAt v) k
    (∃ w, r w=k ∧ S.incomingRow w=r v ∧ S.nodeDepth w=S.nodeDepth v+1 ∧
      (p.inside,p.outside)=((tablePort hd (S.tableAt w) (r v)).outside,(tablePort hd (S.tableAt w) (r v)).inside)) ∨
    (∃ g, k=gap ∧ S.gapOwner g=some v ∧ ∀ xy, S.gapBond hd xy g=(p.inside,p.outside)) := by
  induction S generalizing entrance with
  | vacant => exact Empty.elim v
  | colony T j J ch ih =>
    cases v with
    | none =>
      let i : ↥(T.2.1.erase j.val) := ⟨k,hk⟩
      rcases (ch i).first_port hd (tablePort hd T k) (fun u ↦ r (some ⟨i,u⟩)) (r none) gap (layout.2 i).2 (ok i).1 with
        ⟨w,rank,par,level,bond⟩ | ⟨g,rank,own,bond⟩
      · exact .inl ⟨some ⟨i,w⟩,((layout.2 i).1.trans rank).symm,par,congrArg Nat.succ level,bond.symm⟩
      · exact .inr ⟨⟨i,g⟩,(layout.2 i).1.trans rank,by simp [BranchShape.gapOwner,own],fun _ ↦ bond _⟩
    | some q =>
      obtain ⟨i,v⟩ := q
      rcases ih i (fun u ↦ r (some ⟨i,u⟩)) (r none) (layout.2 i).2 (ok i).2 v hk with
        ⟨w,rank,par,level,bond⟩ | ⟨g,rank,own,bond⟩
      · exact .inl ⟨some ⟨i,w⟩,rank,par,congrArg Nat.succ level,bond⟩
      · exact .inr ⟨⟨i,g⟩,rank,by simp [BranchShape.gapOwner,own],fun _ ↦ bond _⟩

/-- In any nonvacant chart the actual owner of a gap carries the gap
label among its outgoing rows and that row gives the hidden physical bond. -/
theorem BranchShape.gap_row (hd : 2≤d) (S : BranchShape d) (r : S.Nodes → ℕ) (entrance gap : ℕ)
    (layout : S.rankLayout r entrance gap) (g : S.Gaps) :
    (S.gapOwner g=none ∧ S.firstRank r gap=gap ∧ ∀ xy, S.gapBond hd xy g=xy) ∨
    ∃ v, S.gapOwner g=some v ∧ gap∈(S.tableAt v).2.1.erase (S.incomingRow v) ∧
      ∀ xy, S.gapBond hd xy g=((tablePort hd (S.tableAt v) gap).inside,(tablePort hd (S.tableAt v) gap).outside) := by
  induction S generalizing entrance with
  | vacant => exact .inl ⟨rfl,rfl,fun _ ↦ rfl⟩
  | colony T j J ch ih =>
    obtain ⟨i,g⟩ := g
    rcases ih i (fun u ↦ r (some ⟨i,u⟩)) (r none) (layout.2 i).2 g with ⟨own,rank,bond⟩ | ⟨v,own,mem,bond⟩
    · have hr := (layout.2 i).1.trans rank
      exact .inr ⟨none,by simp [BranchShape.gapOwner,own],hr ▸ i.property,fun _ ↦ (bond _).trans (congrArg (fun k ↦ ((tablePort hd T k).inside,(tablePort hd T k).outside)) hr)⟩
    · exact .inr ⟨some ⟨i,v⟩,by simp [BranchShape.gapOwner,own],mem,fun _ ↦ bond _⟩

/-- The root rank and the full marked rows determine the oriented
shape recursively. Every real child is addressed by its own rank,
including when several exits run along the same physical bond. -/
theorem BranchShape.eq_of_ranked_rows (S U : BranchShape d) (a : S.Nodes → Fin n) (b : U.Nodes → Fin n)
    (T : Fin n → Table d) (J : Fin n → Finset ℕ) (incoming : ℕ)
    (hs : S.rankLayout (fun v ↦ (a v).val) incoming (n+1)) (ht : U.rankLayout (fun v ↦ (b v).val) incoming (n+1))
    (start : S.firstRank (fun v ↦ (a v).val) (n+1)=U.firstRank (fun v ↦ (b v).val) (n+1))
    (sa : ∀ v, S.tableAt v=T (a v) ∧ S.marksAt v=J (a v))
    (sb : ∀ v, U.tableAt v=T (b v) ∧ U.marksAt v=J (b v)) : S=U := by
  induction S generalizing U incoming with
  | vacant =>
    cases U with
    | vacant => rfl
    | colony A k K bs => change n+1=(b none).val at start; have := (b none).isLt; omega
  | colony A j K as ih =>
    cases U with
    | vacant => change (a none).val=n+1 at start; have := (a none).isLt; omega
    | colony B k L bs =>
      have hr : a none=b none := Fin.ext start
      obtain rfl : A=B := (sa none).1.trans ((congrArg T hr).trans (sb none).1.symm)
      obtain rfl : j=k := Subtype.ext (hs.1.trans ht.1.symm)
      obtain rfl : K=L := Subtype.ext ((sa none).2.trans ((congrArg J hr).trans (sb none).2.symm))
      apply congrArg (BranchShape.colony A j K)
      funext i
      exact ih i (bs i) (fun v ↦ a (some ⟨i,v⟩)) (fun v ↦ b (some ⟨i,v⟩)) _ (hs.2 i).2
        (by change (bs i).rankLayout _ (a none).val (n+1); rw [hr]; exact (ht.2 i).2) ((hs.2 i).1.symm.trans (ht.2 i).1)
        (fun v ↦ sa (some ⟨i,v⟩)) (fun v ↦ sb (some ⟨i,v⟩))

end BRW.Simplified.Dimer
