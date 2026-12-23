module

public import BRW.SimplifiedTwoSidedPairing

@[expose] public section

/-! The pooled stars and terminals of two finite ordinary trees. A different
first word index identifies each component for the sampling construction.
There is no particle or extra edge between their two roots. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Finite vertex set of a complete ordinary prefix, including its distinguished sterile leaf. -/
def prefixVertices (c : SpatialCutPrefix) : Finset (List ℕ) := insert c.1.exitWord c.1.parents

/-- Each such vertex is an actual ordinary particle, and conversely. -/
theorem mem_prefixVertices (c : SpatialCutPrefix) (w : List ℕ) :
    w∈prefixVertices c ↔ w∈ordinaryTree c.1.degree := by
  change _ ↔ w∈(↑(ordinaryTree c.1.degree) : Set (List ℕ))
  rw [c.tree_vertices]; simp [prefixVertices]

/-- Addresses and auxiliary coordinates used when naming the two independent ordinary trees together. -/
def pooledVertices (c f : SpatialCutPrefix) : Finset (List ℕ) :=
  (prefixVertices c).image (List.cons 0) ∪ (prefixVertices f).image (List.cons 1)

/-- The same tagging convention gives the physical positions at either root. -/
def pooledSite (z : Site starDim) (c f : SpatialCutPrefix) : List ℕ → Site starDim
  | [] => 0
  | k::w => if k=0 then position 0 c.directions w else position z f.directions w

/-- The tagged living words of either component are exactly the vertices of its own ordinary tree. -/
theorem pooled_mem (c f : SpatialCutPrefix) (w : List ℕ) :
    (0::w ∈ pooledVertices c f ↔ w∈ordinaryTree c.1.degree) ∧
    (1::w ∈ pooledVertices c f ↔ w∈ordinaryTree f.1.degree) := by simp [pooledVertices,mem_prefixVertices]

/-- Every bond fibre of the finite pooled forest is finite, regardless of coincidences of sites. -/
theorem pooled_finite (z : Site starDim) (c f : SpatialCutPrefix) (b : Sym2 (Site starDim)) :
    (bondTerminals (pooledVertices c f) (pooledSite z c f) b).Finite := by
  let T := pooledVertices c f
  have hs : (Set.univ : Set (Terminal (↑T : Set _))).Finite := by
    apply ((T.finite_toSet.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).preimage Subtype.val_injective.injOn).subset
    intro u _; exact ⟨u.property.1.2.1,Set.mem_univ _⟩
  exact hs.subset (Set.subset_univ _)

/-- The two chosen leaf incidences are actual directed parent terminals in the pooled forest. -/
theorem pooled_leaf_edges (c f : SpatialCutPrefix) :
    IsTreeEdge (pooledVertices c f) (0::c.1.exitWord) ∧ IsTreeEdge (pooledVertices c f) (1::f.1.exitWord) := by
  have hpar (a : SpatialCutPrefix) : a.1.exitWord.dropLast ∈ ordinaryTree a.1.degree := by
    have h := a.1.legal
    rw [← List.dropLast_append_getLast a.1.exit_nonempty] at h
    exact Descriptive.Tree.mem_of_append h
  have he (a : SpatialCutPrefix) (k : ℕ) : (k::a.1.exitWord).dropLast=k::a.1.exitWord.dropLast := by
    obtain ⟨j,r,hr⟩ := List.exists_cons_of_ne_nil a.1.exit_nonempty
    simp [hr]
  exact ⟨⟨by simp,(pooled_mem _ _ _).1.mpr c.1.legal,he c 0 ▸ (pooled_mem _ _ _).1.mpr (hpar c)⟩,
    ⟨by simp,(pooled_mem _ _ _).2.mpr f.1.legal,he f 1 ▸ (pooled_mem _ _ _).2.mpr (hpar f)⟩⟩

/-- A sterile exit in either component has only its parent terminal; the reverse terminal is absent. -/
theorem pooled_leaves_unpaired (c f : SpatialCutPrefix) (u : Terminal (pooledVertices c f : Set (List ℕ))) :
    ¬TruePair (parentTerminal (pooled_leaf_edges c f).1) u ∧ ¬TruePair (parentTerminal (pooled_leaf_edges c f).2) u := by
  have hster (a : SpatialCutPrefix) (k : ℕ) : a.1.exitWord++[k] ∉ ordinaryTree a.1.degree := by
    rw [child_mem_ordinaryTree,a.1.zero_outside _ a.notMem_parents_exit]; simp
  constructor <;> rintro ⟨he,hb⟩
  · have hu := u.property.2 (show u.val.2=true from hb.symm)
    change u.val.1=[] ∨ ∃ k : ℕ, u.val.1++[k]∈pooledVertices c f at hu
    change 0::c.1.exitWord=u.val.1 at he
    rw [← he] at hu
    obtain ⟨k,hk⟩ := hu.resolve_left (by simp)
    exact hster c k ((pooled_mem c f _).1.mp hk)
  · have hu := u.property.2 (show u.val.2=true from hb.symm)
    change u.val.1=[] ∨ ∃ k : ℕ, u.val.1++[k]∈pooledVertices c f at hu
    change 1::f.1.exitWord=u.val.1 at he
    rw [← he] at hu
    obtain ⟨k,hk⟩ := hu.resolve_left (by simp)
    exact hster f k ((pooled_mem c f _).2.mp hk)

/-- The cut bond traversed by the near prefix in its physical orientation. -/
def pairBond (c : SpatialCutPrefix) : Sym2 (Site starDim) := s(c.departureSite,c.arrivalSite)

/-- Facing leaves specify an actual oriented candidate on the pooled bond, in either lexicographic order. -/
theorem pooled_oriented {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    let T : Set (List ℕ) := pooledVertices c f
    let S := pooledSite z c f
    ∃ (l : LeftTerminal T S (pairBond c)) (r : RightTerminal T S (pairBond c)),
      (l.val=parentTerminal (pooled_leaf_edges c f).1 ∧ r.val=parentTerminal (pooled_leaf_edges c f).2) ∨
      (l.val=parentTerminal (pooled_leaf_edges c f).2 ∧ r.val=parentTerminal (pooled_leaf_edges c f).1) := by
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let l := parentTerminal (pooled_leaf_edges c f).1
  let r := parentTerminal (pooled_leaf_edges c f).2
  have hl : l.site S=c.departureSite ∧ l.toward S=c.arrivalSite := by
    obtain ⟨k,u,he⟩ := List.exists_cons_of_ne_nil c.1.exit_nonempty
    simp [l,S,Terminal.site,Terminal.carrier,Terminal.toward,parentTerminal,pooledSite,
      SpatialCutPrefix.departureSite,SpatialCutPrefix.arrivalSite,he]
  have hr : r.site S=position z f.directions f.1.exitWord.dropLast ∧ r.toward S=position z f.directions f.1.exitWord := by
    obtain ⟨k,u,he⟩ := List.exists_cons_of_ne_nil f.1.exit_nonempty
    simp [r,S,Terminal.site,Terminal.carrier,Terminal.toward,parentTerminal,pooledSite,he]
  have hop : Opposite S l r := ⟨fun he ↦ by have hh := congrArg (fun a : Terminal T ↦ a.val.1.head?) he; simp [l,r,parentTerminal] at hh,
    hl.1.trans (h.1.trans hr.2.symm),hl.2.trans (h.2.trans hr.1.symm)⟩
  have hbond : l.bond S=pairBond c := by rw [l.bond_eq_site_toward,hl.1,hl.2,pairBond]
  have hadj := position_child_adj 0 c.directions c.1.exitWord.dropLast (c.1.exitWord.getLast c.1.exit_nonempty)
  rw [List.dropLast_append_getLast] at hadj
  exact orient_opposite hop hbond (by rw [hl.1,hl.2]; exact hadj.ne)

/-- The chosen crossing pair of terminal records on the cut bond. -/
def pooledPair {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    LeftTerminal (pooledVertices c f) (pooledSite z c f) (pairBond c) × RightTerminal (pooledVertices c f) (pooledSite z c f) (pairBond c) :=
  ((pooled_oriented h).choose,(pooled_oriented h).choose_spec.choose)

/-- Adding this pair to the true pairs preserves the matching and imposes precisely one new condition. -/
theorem pooledPair_matching {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    let m := treeTruePairs (pooledVertices c f) (pooledSite z c f) (pooled_finite z c f) (pairBond c)
    pooledPair h ∉ m ∧ Shearer.IsMatching (insert (pooledPair h) m) := by
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let b := pairBond c
  let m := treeTruePairs T S (pooled_finite z c f) b
  let q := pooledPair h
  have hfree : (∀ u, ¬TruePair q.1.val u) ∧ (∀ u, ¬TruePair q.2.val u) := by
    rcases (pooled_oriented h).choose_spec.choose_spec with hq | hq
    · exact ⟨fun u ↦ hq.1 ▸ (pooled_leaves_unpaired c f u).1,fun u ↦ hq.2 ▸ (pooled_leaves_unpaired c f u).2⟩
    · exact ⟨fun u ↦ hq.1 ▸ (pooled_leaves_unpaired c f u).2,fun u ↦ hq.2 ▸ (pooled_leaves_unpaired c f u).1⟩
  let _ := leftTerminalFintype T S b (pooled_finite z c f b)
  let _ := rightTerminalFintype T S b (pooled_finite z c f b)
  have ht (p) (hp : p∈m) : TruePair p.1.val p.2.val := (mem_bondTruePairs T S b).mp hp
  have hl p (hp : p∈m) : q.1≠p.1 := fun he ↦ hfree.1 _ (he ▸ ht p hp)
  have hr p (hp : p∈m) : q.2≠p.2 := fun he ↦ hfree.2 _ (he ▸ (ht p hp).symm)
  have hh := treeTruePairs_matching T S (pooled_finite z c f) b
  refine ⟨fun hq ↦ hl q hq rfl,?_,?_⟩
  · intro u hu v hv he
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · rfl
    · exact (hl _ hv he).elim
    · exact (hl _ hu he.symm).elim
    · exact hh.1 hu hv he
  · intro u hu v hv he
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · rfl
    · exact (hr _ hv he).elim
    · exact (hr _ hu he.symm).elim
    · exact hh.2 hu hv he

end BRW.Simplified
