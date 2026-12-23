module

public import BRW.SimplifiedDimerShapeOwners
public import BRW.SimplifiedDimerEndpointShape
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Recover an addressed configuration from the actual ordered colony names
and its single distinguished slot. In particular, repeated physical bonds
cannot introduce extra copies of the same marked genealogy. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Once the labelled exit words of a realised colony are known, the underlying ordinary sample fixes its whole stopped configuration. -/
theorem localConfig_unique (hd : 2≤d) (T : Table d) (j : ↥T.2.1) (X : Ord.Sample d)
    (a b : {k : LocalConfig T j // Realized (tablePort hd T) T.2.1 j k.1 k.2.1 k.2.2})
    (ha : X∈stoppedCylinder a.val.2.2) (hb : X∈stoppedCylinder b.val.2.2) (hg : a.val.1=b.val.1) : a=b := by
  obtain ⟨⟨g,V,c⟩,ha'⟩ := a
  obtain ⟨⟨k,W,e⟩,hb'⟩ := b
  dsimp only at hg
  subst k
  have hv : (V : Set (List ℕ))=W := (realized_cylinder ha' ha).1.symm.trans (realized_cylinder hb' hb).1
  obtain rfl := coe_injective hv
  have he : c=e := Prod.ext (funext fun w ↦ (ha.1 w).symm.trans (hb.1 w)) (funext fun w ↦ (ha.2 w).symm.trans (hb.2 w))
  subst e; rfl

/-- A shape's root is indexed canonically, whether it is a named colony or the formal vacancy. -/
theorem BranchShape.root_anchor (hd : 2≤d) (S : BranchShape d) :
    (∃ i : S.Nodes, ∀ a, S.nodeKey hd a i=[]) ∨ ∃ i : S.Gaps, ∀ a, S.gapKey hd a i=[] := by
  cases S with
  | vacant => exact .inr ⟨(),fun _ ↦ rfl⟩
  | colony _ _ _ _ => exact .inl ⟨none,fun _ ↦ rfl⟩

/-- Recover every internal assignment of a prescribed forest shape from the distinct colony addresses and vacant addresses on the same ordinary tree. -/
theorem BranchShape.assignment_unique (hd : 2≤d) (S : BranchShape d) (a b : S.Assignment hd)
    (X : Ord.Sample d) (ha : X∈S.realEvent hd a) (hb : X∈S.realEvent hd b)
    (hn : ∀ i, S.nodeKey hd a i=S.nodeKey hd b i) (hv : ∀ i, S.gapKey hd a i=S.gapKey hd b i) : a=b := by
  induction S generalizing X with
  | vacant => exact @Subsingleton.elim Unit _ a b
  | colony T j J ch ih =>
    obtain ⟨a,f⟩ := a
    obtain ⟨b,k⟩ := b
    have eq (i) : a.val.1 i=b.val.1 i := by
      rcases (ch i).root_anchor hd with ⟨u,hu⟩ | ⟨u,hu⟩
      · simpa only [nodeKey,hu,List.append_nil] using hn (some ⟨i,u⟩)
      · simpa only [gapKey,hu,List.append_nil] using hv ⟨i,u⟩
    obtain rfl := localConfig_unique hd T j X a b ha.1 hb.1 (funext eq)
    apply congrArg (Prod.mk a); funext i
    exact ih i (f i) (k i) (branchTrees a.val.1 X i) (ha.2 i) (hb.2 i)
      (fun u ↦ List.append_cancel_left (hn (some ⟨i,u⟩))) (fun v ↦ List.append_cancel_left (hv ⟨i,v⟩))

/-- On a fixed original endpoint record the prescribed sorted names and single formal exit distinguish all realised compatible assignments. -/
theorem BranchShape.ordered_assignment_unique (hd : 2≤d) (S : BranchShape d) (hn : S.normalized) (hc : S.compatible hd)
    (v : S.Gaps) (hu : ∀ j, j=v) (x : Site d) (hs : S.startsAt hd x) (X : Ord.Sample d)
    (a b : S.Assignment hd) (ha : X∈S.realEvent hd a) (hb : X∈S.realEvent hd b)
    (hg : S.gapKey hd a v=S.gapKey hd b v) {n : ℕ} (order : Fin n ≃ S.Nodes) (f : List ℕ → Name) (hf : Function.Injective f)
    (hA : StrictMono (fun i ↦ f (S.nodeKey hd a (order i)))) (hB : StrictMono (fun i ↦ f (S.nodeKey hd b (order i)))) : a=b := by
  have real : S.realWords hd a=S.realWords hd b := by
    ext w; rw [S.one_slot_domain hd a v hu ha,S.one_slot_domain hd b v hu hb,hg]
  have keys : Set.range (S.nodeKey hd a)=Set.range (S.nodeKey hd b) := by
    rw [S.owner_image hd hn hc a x hs X ha,S.owner_image hd hn hc b x hs X hb,real]
  have image (c : S.Assignment hd) : Set.range (fun i ↦ f (S.nodeKey hd c (order i)))=f '' Set.range (S.nodeKey hd c) := by
    ext y; constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,Set.mem_range_self (order i),rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨order.symm i,by simp⟩
  have names := (hA.range_inj_of_wellFoundedLT hB).mp ((image a).trans ((congrArg (f '' ·) keys).trans (image b).symm))
  exact S.assignment_unique hd a b X ha hb (fun i ↦ hf (by simpa using congrFun names (order.symm i))) (fun i ↦ hu i ▸ hg)

end BRW.Simplified.Dimer
