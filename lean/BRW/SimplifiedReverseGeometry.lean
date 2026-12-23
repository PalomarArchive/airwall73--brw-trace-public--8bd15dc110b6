module

public import BRW.SimplifiedReverseFields

@[expose] public section

/-! Occupied addresses and positions of the reversed plane tree. There is no
restriction on sites along the path, so the same reversal applies inside a
dimer and to the far tree of a finite facing-leaf pair. -/

noncomputable section
open LatticeProb
open scoped Classical
namespace BRW.Simplified
variable {d : ℕ}

/-- The old owner of a slot becomes the owner at the reversed suffix. -/
theorem reverseAddress_owner (l r : List ℕ) (k : ℕ) : reverseAddress (l++k::r) l = r.reverse := by
  simpa using reverseAddress_side l r [] k (by simp)

/-- Strictly before the endpoint an occupied word has all its prefixes occupied, including the next chosen slot. -/
theorem path_child_legal {X : Ord.Sample d} {v l r : List ℕ} {k : ℕ} (hv : v ∈ ordinaryTree X.1)
    (h : v=l++k::r) : k < X.1 l := by
  have hpath : (l++[k])++r ∈ ordinaryTree X.1 := by simpa [List.append_assoc,← h] using hv
  exact ((child_mem_ordinaryTree ..).mp (Descriptive.Tree.mem_of_append hpath)).2

/-- At every owner, reversal preserves the physical site and gives a legal new root-to-owner path. -/
theorem reversed_owners (X : Ord.Sample d) (x y : Site d) (v : List ℕ) (s t : Dir d)
    (hv : v ∈ ordinaryTree X.1) (hy : y = position x X.2 v.dropLast)
    (l r : List ℕ) (k : ℕ) (hs : v=l++k::r) :
    let Y := rerootFields v s t X
    position y Y.2 r.reverse = position x X.2 l ∧ r.reverse ∈ ordinaryTree Y.1 := by
  let Y := rerootFields v s t X
  change position y Y.2 r.reverse = _ ∧ r.reverse ∈ ordinaryTree Y.1
  induction r generalizing l k with
  | nil => simpa [hs] using And.intro hy (root_mem_ordinaryTree Y.1)
  | cons j r ih =>
    have hs' : v=(l++[k])++j::r := by simpa [List.append_assoc] using hs
    obtain ⟨hp,hm⟩ := ih (l++[k]) j hs'
    have he : reverseEdge v (l++[k]) = r.reverse++[j] := by
      rw [hs',reverseEdge_internal _ _ (by simp) (by simp),List.reverse_cons]
    have hn : l++[k] ≠ v := by rw [hs']; simp
    have hpref : l++[k] <+: v := hs' ▸ List.prefix_append _ _
    have hdir := rerootFields_step v (l++[k]) s t X
    rw [he,rerootStep,ite_eq_right hn,ite_eq_left ⟨hpref,by simp⟩] at hdir
    have ha : reverseAddress v (l++[k]) = r.reverse := hs' ▸ reverseAddress_owner _ _ _
    have hdeg := rerootFields_degree v (l++[k]) s t X
    rw [ha] at hdeg
    rw [List.reverse_cons,position_child,child_mem_ordinaryTree]
    refine ⟨?_,hm,?_⟩
    · rw [hp,show Y.2 (r.reverse++[j]) = _ from hdir,dirVec_oppositeStep,position_child]
      abel
    · change j < (rerootFields v s t X).1 r.reverse
      rw [hdeg]; exact path_child_legal hv hs'

/-- Neither the outgoing steps nor their directions change inside an attached side branch. -/
theorem reversed_side_step (X : Ord.Sample d) (s t : Dir d) (l r u : List ℕ) {k j : ℕ} (hj : j≠k) :
    (rerootFields (l++k::r) s t X).2 (r.reverse++j::u) = X.2 (l++j::u) := by
  have hn : ¬ l++j::u <+: l++k::r := by
    rintro ⟨q,hq⟩
    have he : (j::u)++q=k::r := List.append_cancel_left (as := l) (by simpa [List.append_assoc] using hq)
    exact hj (List.cons.inj he).1
  have hne : l++j::u ≠ l++k::r := fun h ↦ hn (h ▸ List.prefix_refl _)
  have he := rerootFields_step (l++k::r) (l++j::u) s t X
  simpa [reverseEdge_side _ _ _ hj,rerootStep,hne,hn] using he

/-- The entire side branch has identical child slots, genealogy and physical positions after reversal. -/
theorem reversed_side (X : Ord.Sample d) (x y : Site d) (l r : List ℕ) (k j : ℕ) (s t : Dir d)
    (hv : l++k::r ∈ ordinaryTree X.1) (hy : y = position x X.2 (l++k::r).dropLast) (hj : j≠k)
    (u : List ℕ) :
    let Y := rerootFields (l++k::r) s t X
    (r.reverse++j::u ∈ ordinaryTree Y.1 ↔ l++j::u ∈ ordinaryTree X.1) ∧
      position y Y.2 (r.reverse++j::u) = position x X.2 (l++j::u) ∧
      position y Y.2 (r.reverse++j::u).dropLast = position x X.2 (l++j::u).dropLast := by
  let v := l++k::r
  let Y := rerootFields v s t X
  obtain ⟨ho,hm⟩ := reversed_owners X x y v s t hv hy l r k rfl
  have hl : l ∈ ordinaryTree X.1 := Descriptive.Tree.mem_of_append hv
  have hstep (w : List ℕ) : Y.2 (r.reverse++j::w)=X.2 (l++j::w) := reversed_side_step X s t _ _ _ hj
  induction u using List.reverseRecOn with
  | nil =>
    have hd := rerootFields_degree v l s t X
    rw [show reverseAddress v l = r.reverse from reverseAddress_owner ..] at hd
    dsimp only [Y,v] at ho hm hd hstep
    simp [child_mem_ordinaryTree,hd,ho,hm,hl,hstep []]
  | append_singleton u i ih =>
    have hd := rerootFields_degree v (l++j::u) s t X
    rw [show reverseAddress v (l++j::u) = r.reverse++j::u from reverseAddress_side l r (j::u) k (by simpa using hj)] at hd
    have he : ∀ m : List ℕ, m++j::(u++[i]) = (m++j::u)++[i] := fun _ ↦ by simp
    have hst := hstep (u++[i])
    dsimp only [Y,v] at hd hst
    simp only [he] at hst ⊢
    simp only [child_mem_ordinaryTree,position_child,List.dropLast_concat,hd,ih.1,ih.2.1,hst,iff_self,and_self]

end BRW.Simplified
