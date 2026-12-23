module

public import BRW.SimplifiedReverseGeometry
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! Reorientation of the finite far prefix of a pair. The last slot in
the forward prefix has an auxiliary sampled step. After reversal that slot
is replaced by a facing leaf at the specified cut bond. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private leaf_prefix_eq from BRW.ProofCuttingIdentity

/-- A selected nonroot leaf is again a legal sterile leaf at the reversed address. -/
theorem reversed_leaf (X : Ord.Sample starDim) (v : List ℕ) (s t : Dir starDim) (hv : OrdinaryLeaf X v) :
    OrdinaryLeaf (rerootFields v s t X) v.reverse := by
  obtain ⟨k,r,rfl⟩ := List.exists_cons_of_ne_nil hv.1
  let v := k::r
  have hm := (reversed_owners X 0 (position 0 X.2 v.dropLast) v s t hv.2.1 rfl [] r k rfl).2
  have hd := rerootFields_degree v [] s t X
  rw [show reverseAddress v []=r.reverse from reverseAddress_owner [] r k] at hd
  have hleaf := rerootFields_degree v v s t X
  rw [show reverseAddress v v=v.reverse by simpa using reverseAddress_below v []] at hleaf
  refine ⟨by simp,?_,hleaf.trans hv.2.2⟩
  rw [List.reverse_cons,child_mem_ordinaryTree]
  refine ⟨hm,?_⟩
  rw [show (rerootFields (k::r) s t X).1 r.reverse = X.1 [] from hd]
  exact path_child_legal hv.2.1 (l := []) rfl

/-- Reversal bijects all particles in the ordinary tree; a genuine sterile endpoint has no descendants. -/
theorem reversed_leaf_vertices (X : Ord.Sample starDim) (v : List ℕ) (s t : Dir starDim) (hv : OrdinaryLeaf X v) (w : List ℕ) :
    reverseAddress v w ∈ ordinaryTree (rerootFields v s t X).1 ↔ w∈ordinaryTree X.1 := by
  have hn := reversed_leaf X v s t hv
  obtain ⟨c,hc⟩ : ∃ c : SpineAddress v, c.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases c with
  | below u =>
    rw [SpineAddress.word,reverseAddress_below]
    by_cases hu : u=[]
    · simpa [hu] using iff_of_true hn.2.1 hv.2.1
    · exact iff_of_false (fun h ↦ hu (by simpa using leaf_prefix_eq hn.2.2 h (List.prefix_append ..)))
        (fun h ↦ hu (by simpa using leaf_prefix_eq hv.2.2 h (List.prefix_append ..)))
  | side l k r u h hi =>
    subst v
    rw [SpineAddress.word,reverseAddress_side _ _ _ _ hi]
    cases u with
    | nil =>
      simp only [List.append_nil]
      exact iff_of_true (reversed_owners X 0 _ _ s t hv.2.1 rfl l r k rfl).2 (Descriptive.Tree.mem_of_append hv.2.1)
    | cons j u => exact (reversed_side X 0 _ _ _ _ _ s t hv.2.1 rfl (by simpa using hi) u).1

/-- The reversed ordinary sample belongs to a unique finite prefix with the new leaf in the old entrance slot. -/
theorem exists_reversed_prefix (c : SpatialCutPrefix) (t : Dir starDim) :
    ∃! f : SpatialCutPrefix, f.1.exitWord=c.1.exitWord.reverse ∧
      rerootFields c.1.exitWord (c.directions c.1.exitWord) t c.ordinary ∈ f.ordinaryEvent := by
  let v := c.1.exitWord
  let s := c.directions v
  let X := c.ordinary
  let Y := rerootFields v s t X
  have hv : OrdinaryLeaf X v := c.ordinaryEvent_leaf c.ordinary_mem_event
  have hf : (ordinaryTree X.1 : Set (List ℕ)).Finite := by
    change (↑(ordinaryTree c.1.degree) : Set (List ℕ)).Finite
    rw [c.tree_vertices]
    exact c.1.parents.finite_toSet.union (Set.finite_singleton _)
  have he : (ordinaryTree Y.1 : Set (List ℕ)) = reverseAddress v '' (ordinaryTree X.1 : Set _) := by
    ext w
    obtain ⟨w,rfl⟩ := (reverseAddressEquiv v).surjective w
    constructor
    · intro h; exact ⟨w,(reversed_leaf_vertices X v s t hv w).mp h,rfl⟩
    · rintro ⟨u,hu,he⟩
      obtain rfl := (reverseAddressEquiv v).injective he
      exact (reversed_leaf_vertices X v s t hv u).mpr hu
  exact SpatialCutPrefix.existsUnique_ordinary Y (reversed_leaf X v s t hv) (he ▸ hf.image _)

/-- Actual plane prefix at the far root, with the prescribed replacement step into its facing leaf. -/
def reversePrefix (c : SpatialCutPrefix) (t : Dir starDim) : SpatialCutPrefix := (exists_reversed_prefix c t).exists.choose

/-- The reversed word and the ordinary field cylinder of the reoriented finite tree. -/
theorem reversePrefix_spec (c : SpatialCutPrefix) (t : Dir starDim) :
    (reversePrefix c t).1.exitWord=c.1.exitWord.reverse ∧
      rerootFields c.1.exitWord (c.directions c.1.exitWord) t c.ordinary ∈ (reversePrefix c t).ordinaryEvent :=
  (exists_reversed_prefix c t).exists.choose_spec

/-- All original particles except the facing leaf are carried bijectively to the reversed prefix. -/
theorem reversePrefix_parents (c : SpatialCutPrefix) (t : Dir starDim) :
    (reversePrefix c t).1.parents = c.1.parents.map (reverseAddressEquiv c.1.exitWord).toEmbedding := by
  let f := reversePrefix c t
  let v := c.1.exitWord
  let s := c.directions v
  let Y := rerootFields v s t c.ordinary
  obtain ⟨he,hf⟩ := reversePrefix_spec c t
  have htree := f.ordinaryEvent_tree hf
  have old (w : List ℕ) : w∈c.1.parents ↔ w∈ordinaryTree c.ordinary.1 ∧ w≠v := by
    have hu := c.tree_vertices
    have hn := c.notMem_parents_exit
    change _ ↔ w∈(ordinaryTree c.1.degree : Set _) ∧ w≠c.1.exitWord
    rw [hu]; simp only [Set.mem_union,mem_coe,Set.mem_singleton_iff]
    grind
  have new (w : List ℕ) : w∈f.1.parents ↔ w∈ordinaryTree Y.1 ∧ w≠v.reverse := by
    change _ ↔ w∈(ordinaryTree Y.1 : Set _) ∧ _
    rw [htree,f.tree_vertices,← he]
    have hn := f.notMem_parents_exit
    simp only [Set.mem_union,mem_coe,Set.mem_singleton_iff]
    change _ ↔ (_ ∨ w=f.1.exitWord) ∧ w≠f.1.exitWord
    grind
  have heq : reverseAddress v v=v.reverse := by simpa using reverseAddress_below v []
  ext w
  obtain ⟨w,rfl⟩ := (reverseAddressEquiv v).surjective w
  change (reverseAddressEquiv v) w∈f.1.parents ↔ (reverseAddressEquiv v) w∈c.1.parents.map (reverseAddressEquiv v).toEmbedding
  rw [mem_map_equiv,Equiv.symm_apply_apply]
  change reverseAddress v w∈f.1.parents ↔ w∈c.1.parents
  rw [new,old,reversed_leaf_vertices c.ordinary v s t (c.ordinaryEvent_leaf c.ordinary_mem_event),← heq]
  exact and_congr_right fun _ ↦ not_congr (reverseAddressEquiv v).injective.eq_iff

/-- Reorienting the far plane prefix preserves its complete probability weight, including all side families. -/
theorem reversePrefix_weight (p : CriticalOffspring) (c : SpatialCutPrefix) (t : Dir starDim) :
    (reversePrefix c t).weight p=c.weight p := by
  let f := reversePrefix c t
  let v := c.1.exitWord
  let s := c.directions v
  have hp := reversePrefix_parents c t
  have hf := (f.mem_ordinaryEvent _).mp (reversePrefix_spec c t).2
  rw [SpatialCutPrefix.weight,SpatialCutPrefix.weight,hp,card_map,prod_map]
  congr 1
  apply prod_congr rfl
  intro w hw
  have hmm : reverseAddress v w∈f.1.parents := by rw [show f.1.parents=_ from hp]; exact mem_map_of_mem _ hw
  exact congrArg p.μ ((hf.1 _ hmm).symm.trans (rerootFields_degree v w s t c.ordinary))

end BRW.Simplified
