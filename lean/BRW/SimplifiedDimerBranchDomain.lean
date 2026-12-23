module

public import BRW.SimplifiedDimerNamedDensity
public import BRW.SimplifiedDimerOrdinarySlot

@[expose] public section

/-! Complete particle and vacancy addresses of a labelled marked dimer
shape, read on the same ordinary sample as its configuration density. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The unread roots of an assignment, including one distinguished root for the bare formal vacancy. -/
def BranchShape.Gaps : BranchShape d → Type
  | .vacant => Unit
  | .colony _ _ _ ch => (i : _) × (ch i).Gaps

/-- The original particle word for an unread exit, obtained by concatenating the labelled attachments. -/
def BranchShape.gapKey (hd : 2≤d) : (s : BranchShape d) → s.Assignment hd → s.Gaps → List ℕ
  | .vacant,_,_ => []
  | .colony _ _ _ ch,a,⟨i,v⟩ => a.1.val.1 i++(ch i).gapKey hd (a.2 i) v

/-- The complete finite set of real interior particles of a configured forest shape. -/
def BranchShape.realWords (hd : 2≤d) : (s : BranchShape d) → s.Assignment hd → Finset (List ℕ)
  | .vacant,_ => ∅
  | .colony _ _ _ ch,a => a.1.val.2.1 ∪ univ.biUnion (fun i ↦ ((ch i).realWords hd (a.2 i)).image (a.1.val.1 i++·))

/-- Occurrence of all local addressed cylinders, before multiplying by the marking probabilities. -/
def BranchShape.realEvent (hd : 2≤d) : (s : BranchShape d) → s.Assignment hd → Set (Ord.Sample d)
  | .vacant,_ => Set.univ
  | .colony _ _ _ ch,a => stoppedCylinder a.1.val.2.2 ∩ {X | ∀ i, branchTrees a.1.val.1 X i∈(ch i).realEvent hd (a.2 i)}

/-- Probability of the specified local mark subsets conditional on the entire realised shape. -/
def BranchShape.markProb (p : CriticalOffspring) (hd : 2≤d) : BranchShape d → ℝ≥0∞
  | .vacant => 1
  | .colony T _ J ch => tableMarkMeasure p hd T {J.val} * ∏ i, (ch i).markProb p hd

/-- The recursive occurrence weight separates exactly into the actual cylinders and the conditional marking law. -/
theorem BranchShape.occurrence_eq_indicator (p : CriticalOffspring) (hd : 2≤d) (s : BranchShape d)
    (a : s.Assignment hd) (X : Ord.Sample d) :
    s.occurrence p hd a X=(s.realEvent hd a).indicator (fun _ ↦ s.markProb p hd) X := by
  induction s generalizing X with
  | vacant => simp [realEvent,occurrence,markProb]
  | colony T j J ch ih =>
    by_cases hh : X∈stoppedCylinder a.1.val.2.2
    · by_cases hy : ∀ i, branchTrees a.1.val.1 X i∈(ch i).realEvent hd (a.2 i)
      · simp only [occurrence,Set.indicator_of_mem hh,ih]
        simp [realEvent,markProb,hh,hy]
      · obtain ⟨i,hi⟩ := not_forall.mp hy
        have hz := (ih i (a.2 i) (branchTrees a.1.val.1 X i)).trans (Set.indicator_of_notMem hi _)
        have hp : (∏ k, (ch k).occurrence p hd (a.2 k) (branchTrees a.1.val.1 X k))=0 := Finset.prod_eq_zero (mem_univ i) hz
        have hn : X∉(BranchShape.colony T j J ch).realEvent hd a := fun he ↦ hy he.2
        rw [occurrence,Set.indicator_of_mem hh,hp,mul_zero,Set.indicator_of_notMem hn]
    · rw [occurrence,Set.indicator_of_notMem hh,Set.indicator_of_notMem (fun he ↦ hh he.1)]

/-- Any real ordinary particle is internal or descends from a unique first-exit address. -/
theorem first_exit_covers {a x : Site d} (hx : x∈sites a) (X : Ord.Sample d) (w : List ℕ) (hw : w∈ordinaryTree X.1) :
    w∈interior a x X ∨ ∃ v∈exits a x X, v <+: w := by
  induction w using List.reverseRecOn with
  | nil => exact .inl (root_interior hx X)
  | append_singleton u k ih =>
    obtain ⟨hu,hk⟩ := (child_mem_ordinaryTree ..).mp hw
    rcases ih hu with hi | ⟨v,hv,hp⟩
    · by_cases h : position x X.2 (u++[k])∈sites a
      · exact .inl ((child_interior ..).mpr ⟨hi,hk,h⟩)
      · exact .inr ⟨_,(child_exit ..).mpr ⟨hi,hk,h⟩,List.prefix_refl _⟩
    · exact .inr ⟨v,hv,hp.trans (List.prefix_append ..)⟩

/-- In a realised complete shape each real word and every unread root is a legal particle, and every other particle lies below an unread root. -/
theorem BranchShape.domain (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) (X : Ord.Sample d) (h : X∈s.realEvent hd a) :
    (∀ w∈s.realWords hd a, w∈ordinaryTree X.1) ∧
    (∀ i, s.gapKey hd a i∈ordinaryTree X.1) ∧
    (∀ w∈ordinaryTree X.1, w∈s.realWords hd a ∨ ∃ i, s.gapKey hd a i <+: w) := by
  induction s generalizing X with
  | vacant =>
    exact ⟨fun w hw ↦ (notMem_empty _ hw).elim,fun _ ↦ root_mem_ordinaryTree _,fun w _ ↦ .inr ⟨(),List.nil_prefix⟩⟩
  | colony T j J ch ih =>
    obtain ⟨hV,hfit⟩ := realized_cylinder a.1.property h.1
    let g := a.1.val.1
    have exit (i) : g i∈exits T.1 ((tablePort hd T) j).inside X := hfit.2.1 ▸ Set.mem_range_self i
    have sub (i) := ih i (a.2 i) (branchTrees g X i) (h.2 i)
    have inChild (i) (w) (hw : w∈(ch i).realWords hd (a.2 i)) : g i++w∈(BranchShape.colony T j J ch).realWords hd a :=
      mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hw⟩)
    refine ⟨?_,?_,?_⟩
    · intro w hw
      rcases mem_union.mp hw with hi | he
      · exact (show w∈interior T.1 ((tablePort hd T) j).inside X from hV ▸ hi).1
      · obtain ⟨i,_,hh⟩ := mem_biUnion.mp he
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
        exact (branchTrees_particle g X i (exit i).2.1 _).mp ((sub i).1 _ hv)
    · rintro ⟨i,v⟩; exact (branchTrees_particle g X i (exit i).2.1 _).mp ((sub i).2.1 v)
    · intro w hw
      rcases first_exit_covers ((tablePort hd T) j).inside_mem X w hw with hi | ⟨v,hv,hp⟩
      · exact .inl (mem_union_left _ ((Set.ext_iff.mp hV w).mp hi))
      · obtain ⟨i,rfl⟩ := hfit.2.1.symm ▸ hv
        obtain ⟨u,rfl⟩ := hp
        rcases (sub i).2.2 u ((branchTrees_particle g X i (exit i).2.1 _).mpr hw) with hreal | ⟨k,hk⟩
        · exact .inl (inChild i u hreal)
        · exact .inr ⟨⟨i,k⟩,(List.prefix_append_right_inj (g i)).mpr hk⟩

end BRW.Simplified.Dimer
