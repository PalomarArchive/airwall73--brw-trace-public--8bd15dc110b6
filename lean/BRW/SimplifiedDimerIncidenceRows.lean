module

public import BRW.SimplifiedDimerActualExitRows
public import BRW.SimplifiedDimerEndpointWindow

@[expose] public section

/-! Locate both ends of every incidence of the native ranked endpoint
chart on the particle genealogy, before or after naming the colonies. -/

noncomputable section
open LatticeProb Finset Set
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The entering row of a realized shape is an actual row of its table. -/
theorem BranchShape.incoming_mem (S : BranchShape d) (u : S.Nodes) : S.incomingRow u∈(S.tableAt u).2.1 := by
  induction S with
  | vacant => exact Empty.elim u
  | colony T j J ch ih => cases u with
    | none => exact j.property
    | some q => exact ih q.1 q.2

/-- The concrete key for the entering row is the root formal or the
upward particle incidence at the actual entry of that colony. -/
theorem BranchShape.address_incoming (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (r : List ℕ) (u : S.Nodes) :
    S.incidenceAddress hd a r u ⟨S.incomingRow u,S.incoming_mem u⟩=incomingAddress (r++S.nodeKey hd a u) := by
  induction S generalizing r with
  | vacant => exact Empty.elim u
  | colony T j J ch ih => cases u with
    | none => simp [BranchShape.incidenceAddress,BranchShape.incomingRow,BranchShape.nodeKey,stoppedAddress]
    | some q =>
      change (ch q.1).incidenceAddress hd (a.2 q.1) (r++a.1.val.1 q.1) q.2 _=incomingAddress (r++(a.1.val.1 q.1++_))
      rw [←List.append_assoc]; exact ih q.1 (a.2 q.1) _ q.2

/-- Each other row points down at the exact ordered exit address. -/
theorem BranchShape.address_outgoing (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (r : List ℕ) (u : S.Nodes)
    (i : ↥((S.tableAt u).2.1.erase (S.incomingRow u))) :
    S.incidenceAddress hd a r u ⟨i.val,mem_of_mem_erase i.property⟩=outgoingAddress (r++S.exitWord hd a u i) := by
  induction S generalizing r with
  | vacant => exact Empty.elim u
  | colony T j J ch ih => cases u with
    | none =>
      change stoppedAddress j a.1.val.1 r _=_
      have ne : i.val≠j.val := (Finset.mem_erase.mp i.property).1
      unfold stoppedAddress; rw [dite_eq_right ne]; rfl
    | some q =>
      change (ch q.1).incidenceAddress hd (a.2 q.1) (r++a.1.val.1 q.1) q.2 _=outgoingAddress (r++(a.1.val.1 q.1++_))
      rw [←List.append_assoc]; exact ih q.1 (a.2 q.1) _ q.2 i

/-- The actual endpoints of any designated exit word give the physical
outward bond in its original ranked row. -/
theorem BranchShape.exit_sites (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (hc : S.compatible hd)
    (x : Site d) (start : S.startsAt hd x) (X : Ord.Sample d) (real : X∈S.realEvent hd a) (u : S.Nodes)
    (i : ↥((S.tableAt u).2.1.erase (S.incomingRow u))) :
    let w := S.exitWord hd a u i
    (position x X.2 w.dropLast,position x X.2 w)=((tablePort hd (S.tableAt u) i.val).inside,(tablePort hd (S.tableAt u) i.val).outside) := by
  induction S generalizing x X with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    let P := tablePort hd T
    have h : x=(P j).inside := start
    subst x
    have fit := (realized_cylinder a.1.property real.1).2
    cases u with
    | none => exact Prod.ext (fit.2.2 i).1 (fit.2.2 i).2
    | some q =>
      obtain ⟨k,v⟩ := q
      let g := a.1.val.1
      let t := (ch k).exitWord hd (a.2 k) v i
      have hh := ih k (a.2 k) (hc k).2 (P k).outside ((ch k).startsAt_exit hd (P k) (hc k).1) (branchTrees g X k) (real.2 k) v i
      change (position (P j).inside X.2 (g k++t).dropLast,position (P j).inside X.2 (g k++t))=_
      rw [List.dropLast_append_of_ne_nil ((ch k).exitWord_ne_nil hd (a.2 k) v i),
        ←branchTrees_position P _ _ g X fit k t.dropLast,←branchTrees_position P _ _ g X fit k t]
      exact hh

/-- A realized shape node is its own true owner, lives in the filled
sample and has the entering sites recorded in its incoming table row.
At the original root the formal outside site is kept separately. -/
theorem BranchShape.entry_data (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (hn : S.normalized) (hc : S.compatible hd)
    (x y : Site d) (ent : S.allowsEntrance hd x y) (X : Ord.Sample d) (real : X∈S.realEvent hd a) (u : S.Nodes) :
    let r := S.nodeKey hd a u
    let P := tablePort hd (S.tableAt u) (S.incomingRow u)
    r∈ordinaryTree X.1 ∧ owner x X.2 r=r ∧ P.inside=position x X.2 r ∧
      P.outside=(if r=[] then y else position x X.2 r.dropLast) ∧ base (position x X.2 r)=(S.tableAt u).1 := by
  induction S generalizing x y X with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    let P := tablePort hd T
    let g := a.1.val.1
    obtain ⟨hx,hy⟩ := ent
    change (P j).inside=x at hx; change (P j).outside=y at hy
    subst x; subst y
    have fit := (realized_cylinder a.1.property real.1).2
    cases u with
    | none =>
      change []∈ordinaryTree X.1 ∧ owner (P j).inside X.2 []=[] ∧ (P j).inside=position (P j).inside X.2 [] ∧ _ ∧ base (position (P j).inside X.2 [])=T.1
      simp only [position_nil]
      exact ⟨root_mem_ordinaryTree _,by simp [owner],True.intro,by simp [BranchShape.nodeKey,BranchShape.tableAt,BranchShape.incomingRow,P],((base_eq_iff ..).mpr (hn.1.symm ▸ (P j).inside_mem)).trans hn.1⟩
    | some q =>
      obtain ⟨i,v⟩ := q
      let t := (ch i).nodeKey hd (a.2 i) v
      obtain ⟨live,own,here,out,cell⟩ := ih i (a.2 i) (hn.2 i) (hc i).2 (P i).outside (P i).inside
        ((ch i).allows_of_accepts hd (P i) (hc i).1) (branchTrees g X i) (real.2 i) v
      have ex : g i∈exits T.1 (P j).inside X := fit.2.1 ▸ Set.mem_range_self i
      have notroot : g i++t≠[] := fun h ↦ ex.1 (List.append_eq_nil_iff.mp h).1
      change g i++t∈ordinaryTree X.1 ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨(branchTrees_particle g X i ex.2.1 _).mp live,(branchTrees_owner hn.1 P _ _ g X fit i _).trans (congrArg (g i++·) own),
        here.trans (branchTrees_position P _ _ g X fit i _),?_,(congrArg base (branchTrees_position P _ _ g X fit i _)).symm.trans cell⟩
      change (tablePort hd ((ch i).tableAt v) ((ch i).incomingRow v)).outside=if g i++t=[] then _ else _
      rw [ite_eq_right notroot]
      change _=position (P j).inside X.2 (g i++t).dropLast
      change _=(if t=[] then (P i).inside else _) at out
      by_cases he : t=[]
      · rw [ite_eq_left he] at out; simpa only [he,List.append_nil] using out.trans (fit.2.2 i).1.symm
      · rw [ite_eq_right he] at out
        rw [List.dropLast_append_of_ne_nil he]
        exact out.trans (branchTrees_position P _ _ g X fit i t.dropLast)

end BRW.Simplified.Dimer
