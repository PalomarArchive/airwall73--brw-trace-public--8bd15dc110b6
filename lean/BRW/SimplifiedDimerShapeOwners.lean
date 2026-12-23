module

public import BRW.SimplifiedDimerGapSites

@[expose] public section

/-! The labels in a realised finite shape name precisely the colonies of
the original addressed spatial tree. Distinct occurrences in one dimer
keep their different ancestor keys. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Every prescribed dimer is indexed by its even, left-hand endpoint. -/
def BranchShape.normalized : BranchShape d → Prop
  | .vacant => True
  | .colony T _ _ children => base T.1=T.1 ∧ ∀ i, (children i).normalized

/-- In a true stopped interior every particle belongs to the root colony. -/
theorem owner_interior {a x : Site d} (hb : base a=a) (X : Ord.Sample d) (w)
    (hw : w∈interior a x X) : owner x X.2 w=[] := by
  have key {y : Site d} (h : y∈sites a) : base y=a := ((base_eq_iff y a).mpr (hb.symm ▸ h)).trans hb
  induction w using List.reverseRecOn with
  | nil => simp [owner]
  | append_singleton u k ih =>
    have hu := (child_interior X u k).mp hw
    rw [owner_child,ite_eq_left ((key (hu.1.2 _ (List.prefix_refl _))).trans (key hu.2.2).symm),ih hu.1]

/-- The first real step to another dimer starts a new original colony at the exit child. -/
theorem owner_exit {a x : Site d} (hb : base a=a) (X : Ord.Sample d) (w) (hw : w∈exits a x X) :
    owner x X.2 w=w := by
  cases w using List.reverseRecOn with
  | nil => exact (hw.1 rfl).elim
  | append_singleton u k =>
    have hu := (child_exit X u k).mp hw
    have parent : base (position x X.2 u)=a := ((base_eq_iff _ a).mpr (hb.symm ▸ hu.1.2 _ (List.prefix_refl _))).trans hb
    rw [owner_child,ite_eq_right (fun h ↦ hu.2.2 ((base_eq_iff ..).mp h.symm |> fun hh ↦ parent ▸ hh))]

/-- Descendant colony ownership computed on a stopped exit subtree coincides at every word with ownership in the original tree. -/
theorem branchTrees_owner {a : Site d} (hb : base a=a) (P : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : ↥(I.erase j) → List ℕ) (X : Ord.Sample d) (hx : Fits P I j g X) (i : ↥(I.erase j)) (w : List ℕ) :
    owner (P j).inside X.2 (g i++w)=g i++owner (P i).outside (branchTrees g X i).2 w := by
  have hr := owner_exit hb X (g i) (show g i∈exits a (P j).inside X from hx.2.1 ▸ Set.mem_range_self i)
  induction w using List.reverseRecOn with
  | nil => simpa [owner] using hr
  | append_singleton u k ih =>
    simp only [← List.append_assoc,owner_child]
    rw [branchTrees_position P I j g X hx i u,branchTrees_position P I j g X hx i (u++[k]),← List.append_assoc]
    split <;> simp_all

/-- The image of the shape's labelled colonies is precisely the set of actual contracted owners of its real particles. -/
theorem BranchShape.owner_image (hd : 2≤d) (S : BranchShape d) (hn : S.normalized) (hc : S.compatible hd)
    (a : S.Assignment hd) (x : Site d) (hs : S.startsAt hd x) (X : Ord.Sample d) (h : X∈S.realEvent hd a) :
    Set.range (S.nodeKey hd a)=owner x X.2 '' (S.realWords hd a : Set (List ℕ)) := by
  induction S generalizing x X with
  | vacant => ext w; exact ⟨fun ⟨i,_⟩ ↦ Empty.elim i,fun ⟨u,hu,_⟩ ↦ (notMem_empty u hu).elim⟩
  | colony T j J ch ih =>
    let g := a.1.val.1
    let P := tablePort hd T
    have he : x=(P j).inside := hs
    subst x
    obtain ⟨hV,hfit⟩ := realized_cylinder a.1.property h.1
    have hsub (i) := ih i (hn.2 i) (hc i).2 (a.2 i) (P i).outside ((ch i).startsAt_exit hd (P i) (hc i).1) (branchTrees g X i) (h.2 i)
    have hreali (i) {u} (hu : u∈(ch i).realWords hd (a.2 i)) : g i++u∈(BranchShape.colony T j J ch).realWords hd a :=
      mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hu⟩)
    ext w
    constructor
    · rintro ⟨k,rfl⟩
      cases k with
      | none =>
        refine ⟨[],mem_union_left _ ((Set.ext_iff.mp hV []).mp (root_interior (P j).inside_mem X)),by simp [owner,nodeKey]⟩
      | some k =>
        obtain ⟨i,k⟩ := k
        obtain ⟨u,hu,hm⟩ := hsub i ▸ Set.mem_range_self k
        exact ⟨g i++u,hreali i hu,(branchTrees_owner hn.1 P _ _ g X hfit i u).trans (congrArg (g i++·) hm)⟩
    · rintro ⟨u,hu,rfl⟩
      rcases mem_union.mp hu with hin | hout
      · exact ⟨none,(owner_interior hn.1 X _ ((Set.ext_iff.mp hV u).mpr hin)).symm⟩
      · obtain ⟨i,_,hh⟩ := mem_biUnion.mp hout
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
        obtain ⟨k,hk⟩ := hsub i |>.symm ▸ (Set.mem_image_of_mem (owner (P i).outside (branchTrees g X i).2) hv)
        exact ⟨some ⟨i,k⟩,(congrArg (g i++·) hk).trans (branchTrees_owner hn.1 P _ _ g X hfit i v).symm⟩

end BRW.Simplified.Dimer
