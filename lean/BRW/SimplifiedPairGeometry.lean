module

public import BRW.SimplifiedPairBoundary

@[expose] public section

/-! Geometry retained in the full-observation pairing. All real particles
of the far component retain their sites and offspring. Every internal
undirected edge retains both endpoints, including on the reversed path. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Rerooting carries both endpoints of every internal edge to those of its reindexed edge, allowing reversal of orientation. -/
theorem reverseEdge_ends (v w : List ℕ) (hn : w≠[]) (hp : ¬v <+: w) :
    s(reverseAddress v w.dropLast,reverseAddress v w)=s((reverseEdge v w).dropLast,reverseEdge v w) := by
  obtain ⟨a,ha⟩ : ∃ a : SpineAddress v, a.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases a with
  | below u => exact (hp (List.prefix_append ..)).elim
  | side l k r t he ht =>
    subst v
    change s(reverseAddress _ (l++t).dropLast,reverseAddress _ (l++t))=s((reverseEdge _ (l++t)).dropLast,reverseEdge _ (l++t))
    cases t with
    | nil =>
      simp only [List.append_nil]
      have hl : l≠[] := by simpa only [SpineAddress.word,List.append_nil] using hn
      obtain ⟨u,i,hu⟩ : ∃ u i, l=u++[i] := ⟨l.dropLast,l.getLast hl,(List.dropLast_append_getLast hl).symm⟩
      subst l
      have h := reverseAddress_owner u (k::r) i
      rw [List.dropLast_concat,show (u++[i])++k::r=u++i::k::r by simp]
      rw [h,show reverseAddress (u++i::k::r) (u++[i])=r.reverse from by simpa using reverseAddress_owner (u++[i]) r k,
        show reverseEdge (u++i::k::r) (u++[i])=(k::r).reverse from by simpa using reverseEdge_internal (u++[i]) (k::r) (by simp) (by simp),
        List.reverse_cons,List.dropLast_concat,Sym2.eq_swap]
    | cons i u =>
      have hi : i≠k := by simpa using ht
      rw [reverseAddress_side _ _ _ _ (by simpa using hi),reverseEdge_side _ _ _ hi]
      cases u using List.reverseRecOn with
      | nil => simp [reverseAddress_owner]
      | append_singleton u j _ =>
        simp only [show ∀ a : List ℕ, a++i::(u++[j])=(a++i::u)++[j] by simp,List.dropLast_concat]
        rw [reverseAddress_side l r (i::u) k (by simpa using hi)]

/-- Undirected internal edges of a cut prefix, with the distinguished vacant slot omitted. -/
def prefixEdges (c : SpatialCutPrefix) : Set (Sym2 (List ℕ)) :=
  {e | ∃ w∈c.1.parents, w≠[] ∧ e=s(w.dropLast,w)}

/-- At the far end, the complete internal genealogy is transported by the particle bijection. -/
theorem reversePrefix_edges (c : SpatialCutPrefix) (t : Dir starDim) :
    prefixEdges (reversePrefix c t)=(Sym2.map (reverseAddress c.1.exitWord)) '' prefixEdges c := by
  let v := c.1.exitWord
  let f := reversePrefix c t
  have steps (a : SpatialCutPrefix) (w : List ℕ) : w∈a.1.parents ∧ w≠[] ↔ w∈a.1.steps ∧ w≠a.1.exitWord := by
    have hn := a.notMem_parents_exit
    have hv := a.1.exit_nonempty
    simp only [Recurrence.PlaneCutPrefix.steps,mem_insert,mem_erase]; grind
  have htip : reverseEdge v v=v.reverse := by simpa using reverseEdge_below v []
  have good (w : List ℕ) : reverseEdge v w∈f.1.parents ∧ reverseEdge v w≠[] ↔ w∈c.1.parents ∧ w≠[] := by
    rw [steps,steps,reversePrefix_steps_iff,(reversePrefix_spec c t).1,← htip]
    change (_ ∧ (reverseEdgeEquiv v) w≠(reverseEdgeEquiv v) v) ↔ _
    rw [(reverseEdgeEquiv v).injective.ne_iff]
  ext e
  constructor
  · rintro ⟨w,hw,hn,rfl⟩
    obtain ⟨u,rfl⟩ := (reverseEdgeEquiv v).surjective w
    obtain ⟨hu,hn'⟩ := (good u).mp ⟨hw,hn⟩
    exact ⟨s(u.dropLast,u),⟨u,hu,hn',rfl⟩,reverseEdge_ends v u hn' ((c.1.rootSide _).mp hu).2⟩
  · rintro ⟨_,⟨u,hu,hn,rfl⟩,rfl⟩
    obtain ⟨hw,hh⟩ := (good u).mpr ⟨hu,hn⟩
    exact ⟨_,hw,hh,reverseEdge_ends v u hn ((c.1.rootSide _).mp hu).2⟩

/-- Every real particle, even in a side family off the reversed path, keeps its physical site. -/
theorem reversePrefix_sites (c : SpatialCutPrefix) (t : Dir starDim) (x : Site starDim) {w : List ℕ} (hw : w∈c.1.parents) :
    position (position x c.directions c.1.exitWord.dropLast) (reversePrefix c t).directions (reverseAddress c.1.exitWord w)=
      position x c.directions w := by
  let v := c.1.exitWord
  let s := c.directions v
  let Y := rerootFields v s t c.ordinary
  let z := position x c.directions v.dropLast
  have hmem : reverseAddress v w∈(reversePrefix c t).1.parents := by
    rw [reversePrefix_parents]; exact mem_map_of_mem _ hw
  rw [← prefix_position _ (reversePrefix_spec c t).2 _ _ (((reversePrefix c t).1.rootSide _).mp hmem).1]
  have hn : ¬v <+: w := ((c.1.rootSide _).mp hw).2
  obtain ⟨a,ha⟩ : ∃ a : SpineAddress v, a.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases a with
  | below u => exact (hn (List.prefix_append ..)).elim
  | side l k r q he hq =>
    change position z Y.2 (reverseAddress v (l++q))=position x c.ordinary.2 (l++q)
    have hv : v∈ordinaryTree c.ordinary.1 := c.1.legal
    rw [he,reverseAddress_side _ _ _ _ hq]
    cases q with
    | nil => simpa only [List.append_nil] using (reversed_owners c.ordinary x z v s t hv rfl l r k he).1
    | cons j q =>
      have hi : j≠k := by simpa using hq
      change position z (rerootFields v s t c.ordinary).2 _=_
      rw [he]
      exact (reversed_side c.ordinary x z l r k j s t (he ▸ hv) (by rw [← he]; rfl) hi q).2.1

/-- Families keep their sizes at all real particles. Hence the star test at the endpoint counts its empty ordered slot as a child. -/
theorem reversePrefix_degree (c : SpatialCutPrefix) (t : Dir starDim) {w : List ℕ} (hw : w∈c.1.parents) :
    (reversePrefix c t).1.degree (reverseAddress c.1.exitWord w)=c.1.degree w := by
  have hp : reverseAddress c.1.exitWord w∈(reversePrefix c t).1.parents := by
    rw [reversePrefix_parents]; exact mem_map_of_mem _ hw
  exact (((reversePrefix c t).mem_ordinaryEvent _).mp (reversePrefix_spec c t).2).1 _ hp |>.symm.trans (rerootFields_degree ..)

end BRW.Simplified
