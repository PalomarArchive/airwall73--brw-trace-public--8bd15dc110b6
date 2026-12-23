module

public import BRW.SimplifiedPairReversal

@[expose] public section

/-! The inverse of the far-prefix reorientation, including the direction
hidden in the marked empty slot. It gives a bijection for each of its ten
possible directions and a prescribed facing bond. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Edges on the path stay on the reversed path. Off the path the edge and child undergo the same address change. -/
theorem reverseEdge_cases (v w : List ℕ) :
    (w <+: v → reverseEdge v w <+: v.reverse) ∧ (¬w <+: v → reverseEdge v w=reverseAddress v w) := by
  obtain ⟨c,hc⟩ : ∃ c : SpineAddress v, c.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases c with
  | below t =>
    simp only [SpineAddress.word,reverseEdge_below,reverseAddress_below,implies_true,and_true]
    intro h
    have hh := h.length_le
    have hnil : t=[] := by simpa using hh
    simp [hnil]
  | side l k r u h hn =>
    subst v
    simp only [SpineAddress.word,reverseAddress_side _ _ _ _ hn]
    cases u with
    | nil =>
      simp only [List.append_nil]
      have hp := List.prefix_append l (k::r)
      by_cases hl : l=[]
      · simp [hl,reverseEdge_nil]
      · rw [reverseEdge_internal _ _ hl (by simp),List.reverse_append]
        exact ⟨fun _ ↦ List.prefix_append ..,fun h ↦ (h hp).elim⟩
    | cons j u =>
      have hj : j≠k := by simpa using hn
      rw [reverseEdge_side _ _ _ hj]
      exact ⟨fun ⟨q,hq⟩ ↦ False.elim (hj (show j=k ∧ u++q=r by simpa [List.append_assoc] using hq).1),fun _ ↦ rfl⟩

/-- The coordinate change is an involution when both the path and external directions are reversed. -/
theorem rerootFields_inverse {d : ℕ} (v : List ℕ) (s t : Dir d) (X : Ord.Sample d) :
    rerootFields v.reverse t s (rerootFields v s t X)=X := by
  apply Prod.ext
  · funext w; simp [rerootFields,reverseAddress_inverse]
  · funext w
    have h₀ : reverseEdge v w=[] ↔ w=[] := by
      constructor
      · intro h; exact (reverseEdgeEquiv v).injective (h.trans (reverseEdge_nil v).symm)
      · rintro rfl; exact reverseEdge_nil v
    have hv : reverseEdge v w=v.reverse ↔ w=v := by
      have h : reverseEdge v v=v.reverse := by simpa using reverseEdge_below v []
      rw [← h]; exact (reverseEdgeEquiv v).injective.eq_iff
    have hp : reverseEdge v w <+: v.reverse ↔ w <+: v :=
      ⟨fun h ↦ by simpa [reverseEdge_inverse] using (reverseEdge_cases v.reverse _).1 h,(reverseEdge_cases v w).1⟩
    simp only [rerootFields,List.reverse_reverse,reverseEdge_inverse,rerootStep,hv,hp,not_congr h₀]
    split_ifs
    · rw [Equiv.swap_comm t s]; exact Equiv.swap_apply_self _ _ _
    · exact oppositeStep.left_inv _
    · rfl

/-- A prefix samples exactly the incoming steps at its nonroot living vertices. -/
theorem prefix_steps_iff (c : SpatialCutPrefix) (w : List ℕ) :
    w∈c.1.steps ↔ w∈ordinaryTree c.ordinary.1 ∧ w≠[] := by
  change _ ↔ w∈(↑(ordinaryTree c.1.degree) : Set (List ℕ)) ∧ _
  rw [c.tree_vertices]
  simp only [Recurrence.PlaneCutPrefix.steps,mem_insert,mem_erase,Set.mem_union,mem_coe,Set.mem_singleton_iff]
  have := c.1.exit_nonempty
  grind

/-- The surviving direction indices of a finite prefix biject with all direction indices after reversal. -/
theorem reversePrefix_steps_iff (c : SpatialCutPrefix) (t : Dir starDim) (w : List ℕ) :
    reverseEdge c.1.exitWord w∈(reversePrefix c t).1.steps ↔ w∈c.1.steps := by
  let v := c.1.exitWord
  let f := reversePrefix c t
  let s := c.directions v
  let X := c.ordinary
  let Y := rerootFields v s t X
  have hv : OrdinaryLeaf X v := c.ordinaryEvent_leaf c.ordinary_mem_event
  have hy := reversed_leaf X v s t hv
  have htree := f.ordinaryEvent_tree (reversePrefix_spec c t).2
  rw [prefix_steps_iff,prefix_steps_iff]
  have hne : reverseEdge v w≠[] ↔ w≠[] := by
    constructor
    · intro h he; exact h (he ▸ reverseEdge_nil v)
    · intro h he; exact h ((reverseEdgeEquiv v).injective (he.trans (reverseEdge_nil v).symm))
  change (reverseEdge v w∈(↑(ordinaryTree f.1.degree) : Set _) ∧ _) ↔ _
  rw [← htree,hne]
  by_cases h : w <+: v
  · have hu := (reverseEdge_cases v w).1 h
    exact and_congr_left fun _ ↦ iff_of_true (by obtain ⟨l,hl⟩ := hu; exact Descriptive.Tree.mem_of_append (hl ▸ hy.2.1))
      (by obtain ⟨l,hl⟩ := h; exact Descriptive.Tree.mem_of_append (hl ▸ hv.2.1))
  · rw [(reverseEdge_cases v w).2 h]
    exact and_congr_left fun _ ↦ reversed_leaf_vertices X v s t hv w

/-- Transport the entire cylinder, with all side degrees and both endpoint steps, to the reversed cylinder. -/
theorem reversePrefix_transport (c : SpatialCutPrefix) (t : Dir starDim) {X : Ord.Sample starDim} (hX : X∈c.ordinaryEvent) :
    rerootFields c.1.exitWord (c.directions c.1.exitWord) t X ∈ (reversePrefix c t).ordinaryEvent := by
  let v := c.1.exitWord
  let s := c.directions v
  let f := reversePrefix c t
  obtain ⟨he,hc⟩ := reversePrefix_spec c t
  obtain ⟨hD,hZ,hS⟩ := (c.mem_ordinaryEvent _).mp hX
  obtain ⟨hd,_,hst⟩ := (f.mem_ordinaryEvent _).mp hc
  apply (f.mem_ordinaryEvent _).mpr
  refine ⟨fun w hw ↦ ?_,?_,fun i ↦ ?_⟩
  · rw [show f.1.parents=c.1.parents.map (reverseAddressEquiv v).toEmbedding from reversePrefix_parents ..] at hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
    change (rerootFields v s t X).1 (reverseAddress v u)=_
    rw [rerootFields_degree,hD u hu]
    exact (rerootFields_degree v u s t c.ordinary).symm.trans (hd _ (by rw [show f.1.parents=_ from reversePrefix_parents ..]; exact mem_map_of_mem _ hu))
  · rw [he,← show reverseAddress v v = v.reverse by simpa using reverseAddress_below v [],rerootFields_degree]; exact hZ
  · obtain ⟨w,hw⟩ := (reverseEdgeEquiv v).surjective i.val
    have hsz : w∈c.1.steps := (reversePrefix_steps_iff c t w).mp (show (reverseEdgeEquiv v) w∈f.1.steps by rw [hw]; exact i.property)
    have hx' : X.2 w=c.ordinary.2 w := (hS ⟨w,hsz⟩).trans (by simp [SpatialCutPrefix.ordinary,SpatialCutPrefix.directions,hsz])
    rw [← hst i]
    change (rerootFields v s t X).2 i.val=(rerootFields v s t c.ordinary).2 i.val
    rw [← hw]
    change (rerootFields v s t X).2 (reverseEdge v w)=(rerootFields v s t c.ordinary).2 (reverseEdge v w)
    rw [rerootFields_step,rerootFields_step,hx']

/-- The distinguished external step of the reversed prefix points along the prescribed facing bond. -/
theorem reversePrefix_last (c : SpatialCutPrefix) (t : Dir starDim) :
    (reversePrefix c t).directions (reversePrefix c t).1.exitWord=t := by
  let v := c.1.exitWord
  let f := reversePrefix c t
  obtain ⟨h,hf⟩ := reversePrefix_spec c t
  have hs : f.1.exitWord∈f.1.steps := mem_insert_self ..
  have he := ((f.mem_ordinaryEvent _).mp hf).2.2 ⟨_,hs⟩
  change f.directions f.1.exitWord=t
  rw [SpatialCutPrefix.directions,dite_eq_left hs,← he]
  change (rerootFields v (c.directions v) t c.ordinary).2 f.1.exitWord=t
  rw [show f.1.exitWord=v.reverse from h,← show reverseEdge v v=v.reverse by simpa using reverseEdge_below v [],
    rerootFields_step,rerootStep,ite_eq_left rfl]
  exact Equiv.swap_apply_left .. 

/-- Keeping the old external direction makes far-prefix reversal exactly invertible. -/
theorem reversePrefix_inverse (c : SpatialCutPrefix) (t : Dir starDim) :
    reversePrefix (reversePrefix c t) (c.directions c.1.exitWord)=c := by
  let v := c.1.exitWord
  let s := c.directions v
  let f := reversePrefix c t
  let g := reversePrefix f s
  have he : f.1.exitWord=v.reverse := (reversePrefix_spec c t).1
  have hdir : f.directions f.1.exitWord=t := reversePrefix_last c t
  have hg := reversePrefix_transport f s (reversePrefix_spec c t).2
  rw [hdir,he,rerootFields_inverse] at hg
  have hge : g.1.exitWord=v := by rw [show g.1.exitWord=f.1.exitWord.reverse from (reversePrefix_spec f s).1,he,List.reverse_reverse]
  have hv := c.ordinaryEvent_leaf c.ordinary_mem_event
  have hf : (↑(ordinaryTree c.1.degree) : Set (List ℕ)).Finite := by
    rw [c.tree_vertices]; exact c.1.parents.finite_toSet.union (Set.finite_singleton _)
  exact (SpatialCutPrefix.existsUnique_ordinary c.ordinary hv hf).unique ⟨hge,hg⟩ ⟨rfl,c.ordinary_mem_event⟩

/-- With the two external directions fixed the reorientation is a genuine bijection of plane prefixes. -/
def prefixDirectionEquiv (s t : Dir starDim) :
    {c : SpatialCutPrefix // c.directions c.1.exitWord=s} ≃ {f : SpatialCutPrefix // f.directions f.1.exitWord=t} where
  toFun c := ⟨reversePrefix c.val t,reversePrefix_last ..⟩
  invFun f := ⟨reversePrefix f.val s,reversePrefix_last ..⟩
  left_inv c := Subtype.ext (by simpa only [c.property] using reversePrefix_inverse c.val t)
  right_inv f := Subtype.ext (by simpa only [f.property] using reversePrefix_inverse f.val s)

end BRW.Simplified
