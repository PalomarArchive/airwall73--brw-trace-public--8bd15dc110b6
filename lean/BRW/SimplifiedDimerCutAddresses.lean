module

public import BRW.SimplifiedDimerIncidenceRows

@[expose] public section

/-! A physical child edge of the native ranked contraction is determined
by its original exit particle. The hidden slot is distinguished from all
real child ranks. -/

noncomputable section
open LatticeProb Finset Set
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The first position of a branch is either a real rooted node or the
unique vacant branch at the empty relative address. -/
theorem BranchShape.first_word (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (rank : S.Nodes → ℕ) (g : ℕ) :
    (∃ v, S.firstRank rank g=rank v ∧ S.nodeKey hd a v=[]) ∨
      ∃ t, S.firstRank rank g=g ∧ S.gapKey hd a t=[] := by
  cases S with
  | vacant => exact .inr ⟨(),rfl,rfl⟩
  | colony T j J ch => exact .inl ⟨none,rfl,rfl⟩

/-- The outgoing incidence number is the rank of the actual child at
its exit word, or the designated formal label at the actual vacancy. -/
theorem BranchShape.exit_target_word (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (rank : S.Nodes → ℕ) (j g : ℕ)
    (layout : S.rankLayout rank j g) (u : S.Nodes) (b : ↥((S.tableAt u).2.1.erase (S.incomingRow u))) :
    (∃ v, rank v=b.val ∧ S.nodeKey hd a v=S.exitWord hd a u b) ∨
      ∃ t, b.val=g ∧ S.gapKey hd a t=S.exitWord hd a u b := by
  induction S generalizing j with
  | vacant => exact Empty.elim u
  | colony T j' J ch ih =>
    cases u with
    | none =>
      let k : ↥(T.2.1.erase j'.val) := b
      rcases (ch k).first_word hd (a.2 k) (fun v ↦ rank (some ⟨k,v⟩)) g with ⟨v,h,eq⟩ | ⟨t,h,eq⟩
      · exact .inl ⟨some ⟨k,v⟩,((layout.2 k).1.trans h).symm,by change a.1.val.1 k++_=a.1.val.1 k; rw [eq,List.append_nil]⟩
      · exact .inr ⟨⟨k,t⟩,(layout.2 k).1.trans h,by change a.1.val.1 k++_=a.1.val.1 k; rw [eq,List.append_nil]⟩
    | some z =>
      obtain ⟨k,u⟩ := z
      rcases ih k (a.2 k) (fun v ↦ rank (some ⟨k,v⟩)) _ (layout.2 k).2 u b with ⟨v,h,eq⟩ | ⟨t,h,eq⟩
      · exact .inl ⟨some ⟨k,v⟩,h,congrArg (a.1.val.1 k++·) eq⟩
      · exact .inr ⟨⟨k,t⟩,h,congrArg (a.1.val.1 k++·) eq⟩

/-- Original entrance-particle word of a name rank on the complete finite endpoint. -/
def RankedChart.particleKey {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd) (i : Fin C.count) :=
  C.shape.nodeKey hd a (C.order i)

/-- Distinct actual ranked colonies have distinct particle keys. -/
theorem RankedChart.particleKey_injective {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd) :
    Function.Injective (C.particleKey a) := (C.shape.nodeKey_injective hd a).comp C.order.injective

/-- The child's rank in its parent's outgoing table reads exactly its
actual entrance address, even when another exit uses the same lattice bond. -/
theorem RankedChart.child_key {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd) {i j : Fin C.count} (edge : C.childRow i j) :
    C.particleKey a j=C.shape.exitWord hd a (C.order i) ⟨j.val,edge⟩ := by
  rcases C.shape.exit_target_word hd a _ _ _ C.layout (C.order i) ⟨j.val,edge⟩ with ⟨v,rank,word⟩ | ⟨_,h,_⟩
  · have eq : v=C.order j := C.order.symm_apply_eq.mp (Fin.ext rank)
    rw [eq] at word; exact word
  · change j.val=C.count+1 at h; have := j.isLt; omega

/-- The incoming rank of an actual child edge emanates from its true
parent colony in the original ordinary filling. -/
theorem RankedChart.child_slot {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d) (real : X∈C.shape.realEvent hd a)
    {i j : Fin C.count} (edge : C.childRow i j) :
    ∃ w k, C.particleKey a j=w++[k] ∧ outgoingSlot 0 X (C.particleKey a i) w k := by
  let b : ↥((C.shape.tableAt (C.order i)).2.1.erase (C.shape.incomingRow (C.order i))) := ⟨j.val,edge⟩
  let v := C.shape.exitWord hd a (C.order i) b
  have nonempty : v≠[] := C.shape.exitWord_ne_nil hd a _ b
  let k := v.getLast nonempty
  have eq : v.dropLast++[k]=v := List.dropLast_append_getLast nonempty
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize es : C.shape=S at h ⊢; cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have xy := C.shape.exit_sites hd a C.consistent 0 start X real (C.order i) b
  refine ⟨v.dropLast,k,(C.child_key a edge).trans eq.symm,(C.shape.outgoing_rows hd a C.normal C.consistent 0 start X real (C.order i) _ _).mpr ⟨b,eq.symm,congrArg Prod.fst xy,?_⟩⟩
  rw [eq]; exact congrArg Prod.snd xy

end BRW.Simplified.Dimer
