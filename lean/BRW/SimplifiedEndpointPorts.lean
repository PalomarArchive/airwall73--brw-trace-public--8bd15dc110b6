module

public import BRW.SimplifiedPairGeometry

@[expose] public section

/-! Forward, addressed star incidences for the two components of an endpoint cut.
The vacancy contributes to the family size at its owner but has no terminal. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut.SpatialCutPrefix (exitParent_mem)

/-- A star on one side of the cut, including an owner whose only child slot lies on the marked path. -/
abbrev PrefixStar (c : SpatialCutPrefix) := {w : List ℕ // w∈c.1.parents ∧ 0<c.1.degree w}

/-- An incidence on an internal edge, recorded by its star owner and the actual neighbouring particle. -/
abbrev PrefixPort (c : SpatialCutPrefix) := {q : List ℕ × List ℕ // 0<c.1.degree q.1 ∧ s(q.1,q.2)∈prefixEdges c}

/-- The internal edge relation on two real particles is ordinary parent-child adjacency in either direction. -/
theorem prefix_edge_iff (c : SpatialCutPrefix) (u v : List ℕ) :
    s(u,v)∈prefixEdges c ↔ (u∈c.1.parents ∧ u≠[] ∧ u.dropLast=v) ∨
      (v∈c.1.parents ∧ v≠[] ∧ v.dropLast=u) := by
  constructor
  · rintro ⟨w,hw,hn,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr ⟨hw,hn,rfl⟩
    · exact Or.inl ⟨hw,hn,rfl⟩
  · rintro (⟨hw,hn,rfl⟩ | ⟨hw,hn,rfl⟩)
    · exact ⟨_,hw,hn,Sym2.eq_swap⟩
    · exact ⟨_,hw,hn,rfl⟩

/-- Both ends of an internal edge are retained, even when one of the particles is sterile. -/
theorem prefix_edge_vertices {c : SpatialCutPrefix} {u v : List ℕ} (h : s(u,v)∈prefixEdges c) :
    u∈c.1.parents ∧ v∈c.1.parents := by
  have par (w : List ℕ) (hw : w∈c.1.parents) (hn : w≠[]) : w.dropLast∈c.1.parents := by
    obtain ⟨hl,hp⟩ := (c.1.rootSide _).mp hw
    have hh := List.dropLast_append_getLast hn
    refine (c.1.rootSide _).mpr ⟨Descriptive.Tree.mem_of_append (hh.symm ▸ hl),fun hv ↦ hp (hv.trans ?_)⟩
    exact ⟨_,hh⟩
  rcases (prefix_edge_iff ..).mp h with ⟨hw,hn,rfl⟩ | ⟨hw,hn,rfl⟩
  · exact ⟨hw,par _ hw hn⟩
  · exact ⟨par _ hw hn,hw⟩

/-- The original owner of the distinguished slot receives a star name. -/
def slotStar (c : SpatialCutPrefix) : PrefixStar c :=
  ⟨_,exitParent_mem c,by
    have hh := List.dropLast_append_getLast c.1.exit_nonempty
    have h := (child_mem_ordinaryTree c.1.degree _ _).mp (hh.symm ▸ c.1.legal)
    exact Nat.zero_lt_of_lt h.2⟩

/-- The component root has a positive family because the marked slot is nonempty. -/
def componentRoot (c : SpatialCutPrefix) : PrefixStar c := ⟨[],by
  obtain ⟨i,r,he⟩ := List.exists_cons_of_ne_nil c.1.exit_nonempty
  have hh : [i]++r∈ordinaryTree c.1.degree := by simpa [he] using c.1.legal
  have hr := (child_mem_ordinaryTree c.1.degree [] i).mp (Descriptive.Tree.mem_of_append hh)
  exact ⟨(c.1.rootSide _).mpr ⟨hr.1,by simp [he]⟩,Nat.zero_lt_of_lt hr.2⟩⟩

/-- The word chosen by the component root construction is the empty address. -/
theorem componentRoot_val (c : SpatialCutPrefix) : (componentRoot c).val=[] := rfl

/-- Reversal carries real membership, positive family size and internal adjacency separately. -/
theorem reroot_port_fields (c : SpatialCutPrefix) (t : Dir starDim) :
    let e := reverseAddressEquiv c.1.exitWord
    let f := reversePrefix c t
    (∀ w, e w∈f.1.parents ↔ w∈c.1.parents) ∧
    (∀ w, 0<f.1.degree (e w) ↔ 0<c.1.degree w) ∧
    (∀ u v, s(e u,e v)∈prefixEdges f ↔ s(u,v)∈prefixEdges c) := by
  let e := reverseAddressEquiv c.1.exitWord
  let f := reversePrefix c t
  have mem (w) : e w∈f.1.parents ↔ w∈c.1.parents := by
    rw [reversePrefix_parents]; exact mem_map' ..
  refine ⟨mem,?_,?_⟩
  · intro w
    by_cases hw : w∈c.1.parents
    · rw [show f.1.degree (e w)=c.1.degree w from reversePrefix_degree c t hw]
    · rw [f.1.zero_outside _ (mt (mem w).mp hw),c.1.zero_outside _ hw]
  · intro u v
    rw [reversePrefix_edges]
    change Sym2.map e s(u,v)∈(Sym2.map e) '' prefixEdges c ↔ _
    exact (Sym2.map.injective e.injective).mem_set_image

/-- The far-side star coordinates after reversal. -/
def rerootStar (c : SpatialCutPrefix) (t : Dir starDim) : PrefixStar c ≃ PrefixStar (reversePrefix c t) :=
  (reverseAddressEquiv c.1.exitWord).subtypeEquiv fun w ↦
    ((reroot_port_fields c t).1 w).symm.and ((reroot_port_fields c t).2.1 w).symm

/-- The far-side incidence coordinates after reversal. The two actual particles retain their roles as owner and neighbour. -/
def rerootPort (c : SpatialCutPrefix) (t : Dir starDim) : PrefixPort c ≃ PrefixPort (reversePrefix c t) :=
  ((reverseAddressEquiv c.1.exitWord).prodCongr (reverseAddressEquiv c.1.exitWord)).subtypeEquiv fun q ↦
    ((reroot_port_fields c t).2.1 q.1).symm.and ((reroot_port_fields c t).2.2 q.1 q.2).symm

end BRW.Simplified
