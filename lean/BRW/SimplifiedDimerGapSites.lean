module

public import BRW.SimplifiedDimerBranchCylinders

@[expose] public section

/-! Recover the physical sites of a hidden formal exit along an actual
marked colony genealogy. Contracting internal steps only shortens the
route to that exit. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The starting site prescribed by the entrance of a nonempty shape. -/
def BranchShape.startsAt (hd : 2≤d) (x : Site d) : BranchShape d → Prop
  | .vacant => True
  | .colony T j _ _ => x=(tablePort hd T j).inside

/-- Reading the attached port determines the starting site of its entire child. -/
theorem BranchShape.startsAt_exit (hd : 2≤d) {x : Site d} (P : Port x) (S : BranchShape d)
    (h : S.accepts P hd) : S.startsAt hd P.outside := by
  cases S with
  | vacant => trivial
  | colony _ _ _ _ => exact h.1.symm

/-- The prescribed oriented physical bond at a vacancy, retained even when the last step was unsampled. -/
def BranchShape.gapBond (hd : 2≤d) : (S : BranchShape d) → Site d × Site d → S.Gaps → Site d × Site d
  | .vacant,incoming,_ => incoming
  | .colony T _ _ ch,_,⟨i,v⟩ => (ch i).gapBond hd ((tablePort hd T i).inside,(tablePort hd T i).outside) v

/-- Number of external steps before and including this formal exit. -/
def BranchShape.gapDepth : (S : BranchShape d) → S.Gaps → ℕ
  | .vacant,_ => 0
  | .colony _ _ _ ch,⟨i,v⟩ => (ch i).gapDepth v+1

/-- Each contracted step costs at least one true genealogical child step. -/
theorem BranchShape.gapDepth_le (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (v : S.Gaps) :
    S.gapDepth v≤(S.gapKey hd a v).length := by
  induction S with
  | vacant => exact le_rfl
  | colony T j J ch ih =>
    obtain ⟨i,v⟩ := v
    obtain ⟨X,_,_,h⟩ := a.1.property
    have hn := (show a.1.val.1 i∈exits T.1 (tablePort hd T j).inside X from h.2.1 ▸ Set.mem_range_self i).1
    have hl := List.length_pos_iff.mpr hn
    have hi := ih i (a.2 i) v
    simp only [gapDepth,gapKey,List.length_append]; omega

/-- For every realised compatible shape the prescribed bond at any vacancy is exactly its parent and child in the original spatial embedding. -/
theorem BranchShape.read_gapBond (hd : 2≤d) (S : BranchShape d) (hc : S.compatible hd)
    (a : S.Assignment hd) (v : S.Gaps) (incoming : Site d × Site d) (ht : S.startsAt hd incoming.2)
    (X : Ord.Sample d) (h : X∈S.realEvent hd a) :
    let w := S.gapKey hd a v
    S.gapBond hd incoming v=if w=[] then incoming else (position incoming.2 X.2 w.dropLast,position incoming.2 X.2 w) := by
  induction S generalizing incoming X with
  | vacant => rfl
  | colony T j J ch ih =>
    obtain ⟨i,v⟩ := v
    let P := tablePort hd T
    let g := a.1.val.1
    let w := (ch i).gapKey hd (a.2 i) v
    obtain ⟨_,hfit⟩ := realized_cylinder a.1.property h.1
    have hn : g i≠[] := (show g i∈exits T.1 (P j).inside X from hfit.2.1 ▸ Set.mem_range_self i).1
    have hx : incoming.2=(P j).inside := ht
    have childBond :=  ih i (hc i).2 (a.2 i) v ((P i).inside,(P i).outside) ((ch i).startsAt_exit hd (P i) (hc i).1) (branchTrees g X i) (h.2 i)
    change (ch i).gapBond hd _ v=if g i++w=[] then incoming else _
    rw [ite_eq_right (fun he ↦ hn (List.append_eq_nil_iff.mp he).1),childBond]
    change (if w=[] then ((P i).inside,(P i).outside) else _)=(position incoming.2 X.2 (g i++w).dropLast,position incoming.2 X.2 (g i++w))
    rw [hx]
    by_cases hw : w=[]
    · rw [hw]; simp only [ite_true,List.append_nil]; exact Prod.ext (hfit.2.2 i).1.symm (hfit.2.2 i).2.symm
    · rw [ite_eq_right hw,List.dropLast_append_of_ne_nil hw]
      exact Prod.ext (branchTrees_position P _ _ g X hfit i w.dropLast) (branchTrees_position P _ _ g X hfit i w)

end BRW.Simplified.Dimer
