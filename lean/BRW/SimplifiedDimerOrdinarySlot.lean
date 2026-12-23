module

public import BRW.SimplifiedDimerEndpointPrefix

@[expose] public section

/-! A complete ordinary sample pointed at a legal child, with the entire
subtree at that child integrated out. This representation does not require
the child to be a leaf of the underlying ordinary tree. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Recurrence
open BRW.Recurrence.PlaneCutPrefix (specified)
variable {d : ℕ} [NeZero d]

/-- The independent ordinary input with an arbitrary legal child slot left empty, irrespective of that child's actual offspring. -/
def ordinarySlot (X : Ord.Sample d) (v : List ℕ) : SpineRecord d where
  emptySlot := v
  particles w := if w∈ordinaryTree X.1 ∧ ¬v <+: w then .inr (position 0 X.2 w) else .inl ()

/-- Agreeing on the real degrees identifies precisely the entire ordinary root side and the legality of its unexamined child. -/
theorem formal_plane_real (t : PlaneCutPrefix) (X : OffspringField) (h : ∀ w∈t.parents, X w=t.degree w) :
    t.exitWord∈ordinaryTree X ∧ ∀ w, w∈t.parents ↔ w∈ordinaryTree X ∧ ¬t.exitWord <+: w := by
  have eq (w) (hn : ¬t.exitWord <+: w ∨ w=t.exitWord) : w∈ordinaryTree t.degree ↔ w∈ordinaryTree X := by
    have par (i : Fin w.length) : ¬t.exitWord <+: w.take i := by
      intro hp
      rcases hn with hh | rfl
      · exact hh (hp.trans (List.take_prefix ..))
      · have := hp.length_le; simp at this; omega
    constructor
    · intro hw i
      have hi : w.take i∈ordinaryTree t.degree := by
        obtain ⟨a,ha⟩ := List.take_prefix (i : ℕ) w
        exact Descriptive.Tree.mem_of_append (ha ▸ hw)
      rw [h _ ((t.rootSide _).mpr ⟨hi,par i⟩)]; exact hw i
    · intro hw
      have pre (k : ℕ) (hk : k≤w.length) : w.take k∈ordinaryTree t.degree := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hlt : k<w.length := hk
          have hlegal := ih hlt.le
          rw [List.take_succ_eq_append_getElem hlt]
          apply (child_mem_ordinaryTree ..).mpr
          exact ⟨hlegal,h _ ((t.rootSide _).mpr ⟨hlegal,par ⟨k,hlt⟩⟩) ▸ hw ⟨k,hlt⟩⟩
      simpa using pre w.length le_rfl
  refine ⟨(eq _ (.inr rfl)).mp t.legal,fun w ↦ ?_⟩
  rw [t.rootSide]
  exact and_congr_left fun hn ↦ eq _ (.inl hn)

/-- For a finite ordinary tree every legal nonroot child determines exactly one plane prefix whose slot is that child. -/
theorem ordinary_plane_slot (X : OffspringField) (hf : (ordinaryTree X : Set (List ℕ)).Finite)
    (v : List ℕ) (hn : v≠[]) (hv : v∈ordinaryTree X) :
    ∃! t : PlaneCutPrefix, t.exitWord=v ∧ ∀ w∈t.parents, X w=t.degree w := by
  let P := hf.toFinset.filter fun w ↦ ¬v <+: w
  let D (w) := if w∈P then X w else 0
  have mem (w) : w∈P ↔ w∈ordinaryTree X ∧ ¬v <+: w := by simp [P,hf.mem_toFinset]
  have legal (w : List ℕ) (h : w∈ordinaryTree X) (e : ¬v <+: w ∨ w=v) : w∈ordinaryTree D := by
    intro i
    have hi : w.take i∈ordinaryTree X := by obtain ⟨a,ha⟩ := List.take_prefix (i : ℕ) w; exact Descriptive.Tree.mem_of_append (ha ▸ h)
    have hh : ¬v <+: w.take i := by
      intro hp
      rcases e with h' | rfl
      · exact h' (hp.trans (List.take_prefix ..))
      · have := hp.length_le; simp at this; omega
    simpa [D,(mem _).mpr ⟨hi,hh⟩] using h i
  have le (w) : D w≤X w := by dsimp [D]; split <;> omega
  let t : PlaneCutPrefix := ⟨P,v,hn,D,fun _ hw ↦ ite_eq_right hw,legal _ hv (.inr rfl),fun w ↦
    (mem w).trans ⟨fun ⟨a,b⟩ ↦ ⟨legal _ a (.inl b),b⟩,fun ⟨a,b⟩ ↦ ⟨fun i ↦ (a i).trans_le (le _),b⟩⟩⟩
  have ht : ∀ w∈t.parents, X w=t.degree w := fun _ hw ↦ (ite_eq_left hw).symm
  refine ⟨t,⟨rfl,ht⟩,?_⟩
  rintro a ⟨ha,hc⟩
  have same : a.parents=t.parents := by
    ext w; rw [(formal_plane_real a X hc).2,ha]; exact (mem w).symm
  exact PlaneCutPrefix.ext_fields same ha fun w hw ↦ (hc _ hw).symm.trans (ht _ (same ▸ hw))

omit [NeZero d] in
/-- On its ordinary cylinder the decoded complete genealogy is exactly the original sample cut at that child. -/
theorem EndpointCode.ordinary_actual (c : EndpointCode d) (s : Dir d) {X : Ord.Sample d}
    (h : X∈formalExitCylinder c.1 (c.steps s)) :
    c.1.exitWord∈ordinaryTree X.1 ∧ X.2 c.1.exitWord=s ∧
      ordinarySlot X c.1.exitWord=c.record s ∧ position 0 X.2 c.1.exitWord.dropLast=position 0 (c.steps s) c.1.exitWord.dropLast := by
  have ht := formal_plane_real c.1 X.1 h.1
  have pos (w : List ℕ) (hw : w∈c.1.parents) : position 0 X.2 w=position 0 (c.steps s) w := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u k ih =>
      obtain ⟨hl,hn⟩ := (ht.2 _).mp hw
      have hp := (ht.2 u).mpr ⟨Descriptive.Tree.mem_of_append hl,fun he ↦ hn (he.trans (List.prefix_append ..))⟩
      rw [position_child,position_child,ih hp,h.2 _ (mem_insert_of_mem (mem_erase.mpr ⟨by simp,hw⟩))]
  have parent : c.1.exitWord.dropLast∈c.1.parents := by
    have hh := List.dropLast_append_getLast c.1.exit_nonempty
    refine (ht.2 _).mpr ⟨Descriptive.Tree.mem_of_append (hh.symm ▸ ht.1),fun hp ↦ ?_⟩
    have := hp.length_le; have := List.length_pos_iff.mpr c.1.exit_nonempty; simp only [List.length_dropLast] at *; omega
  refine ⟨ht.1,(h.2 _ (mem_insert_self ..)).trans (c.exit_step s),congrArg (SpineRecord.mk _) (funext fun w ↦ ?_),pos _ parent⟩
  by_cases hw : w∈c.1.parents
  · simp [hw,(ht.2 _).mp hw,pos w hw]
  · simp [hw,mt (ht.2 _).mpr hw]

omit [NeZero d] in
/-- The hidden endpoint slot gives a bijection on actual ordinary samples with prescribed outgoing direction. -/
theorem ordinary_slot_code (X : Ord.Sample d) (s : Dir d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite)
    (v : List ℕ) (hn : v≠[]) (hv : v∈ordinaryTree X.1) (hs : X.2 v=s) :
    ∃! c : EndpointCode d, c.1.exitWord=v ∧ X∈formalExitCylinder c.1 (c.steps s) := by
  obtain ⟨t,⟨he,hg⟩,hu⟩ := ordinary_plane_slot X.1 hf v hn hv
  let c : EndpointCode d := ⟨t,fun i ↦ X.2 i.val⟩
  have hc : X∈formalExitCylinder t (c.steps s) := by
    refine ⟨hg,fun w hw ↦ ?_⟩
    rcases mem_insert.mp hw with rfl | hw
    · exact (he ▸ hs).trans (c.exit_step s).symm
    · change X.2 w=if h : w∈t.parents.erase [] then X.2 (⟨w,h⟩ : ↥(t.parents.erase [])) else s
      rw [dite_eq_left hw]
  refine ⟨c,⟨he,hc⟩,?_⟩
  rintro ⟨a,δ⟩ ⟨ha,hδ⟩
  obtain rfl := hu a ⟨ha,hδ.1⟩
  apply congrArg (Sigma.mk a); funext i
  have h := hδ.2 i.val (mem_insert_of_mem i.property)
  change X.2 i.val=(if h : i.val∈a.parents.erase [] then δ ⟨_,h⟩ else s) at h
  rw [dite_eq_left i.property] at h; exact h.symm

end BRW.Simplified.Dimer
