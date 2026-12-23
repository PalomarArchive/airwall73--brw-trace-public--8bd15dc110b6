module

public import BRW.SimplifiedEndpointPorts
public import BRW.SimplifiedEndpointCuts
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! The two forward charts on the original endpoint genealogy.
All address and site statements are in the sample used by the endpoint
measure, before the far component is rerooted or any names are sampled. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private position_with_origin from BRW.ProofGluingReconstruction

/-- Original particle words on both sides, in their original plane order. -/
def endpointParticles (c d : SpatialCutPrefix) : Set (List ℕ) :=
  (c.1.parents : Set _) ∪ (c.1.exitWord ++ ·) '' (d.1.parents : Set _)

/-- Depth of the actual particle carrying the empty slot in a joint forward record. -/
def endpointDepth (c d : SpatialCutPrefix) : ℕ := c.1.exitWord.length+(d.1.exitWord.length-1)

/-- The single unfilled child slot in the original endpoint tree. -/
theorem jointCut_slot {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    (truncateSpine (endpointDepth c d) ω).emptySlot = c.1.exitWord++d.1.exitWord := by
  have hn := List.length_pos_iff.mpr d.1.exit_nonempty
  change spine ω.1 (_+1)=_
  rw [show endpointDepth c d+1=c.1.exitWord.length+d.1.exitWord.length by dsimp [endpointDepth]; omega,
    ← c.continuation_spine h.2,h.1.1.1]

/-- The chart lists exactly the original real particles. No edge or particle beyond the unfilled slot is included. -/
theorem jointCut_particles {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) (w : List ℕ) :
    w∈endpointParticles c d ↔ w∈kestenTree ω.1 ∧ ¬(c.1.exitWord++d.1.exitWord) <+: w := by
  by_cases near : c.1.exitWord <+: w
  · obtain ⟨u,rfl⟩ := near

    have ha : c.1.exitWord++u ∉ c.1.parents := fun hw ↦ ((c.1.rootSide _).mp hw).2 (List.prefix_append ..)
    simp only [endpointParticles,Set.mem_union,mem_coe,ha,false_or,Set.mem_image,List.append_right_inj,exists_eq_right,
      c.continuation_vertex h.2,List.prefix_append_right_inj]
    exact d.1.rootSide_exact h.1.1 u
  · have hf : ¬(c.1.exitWord++d.1.exitWord) <+: w := fun h' ↦ near ((List.prefix_append ..).trans h')
    have he : w∉(c.1.exitWord++·) '' (d.1.parents : Set _) := by rintro ⟨u,_,rfl⟩; exact near (List.prefix_append ..)
    simp [endpointParticles,he,c.1.rootSide_exact h.2.1,near,hf]

/-- The forward near words and the concatenated far words are the actual support of the spatial endpoint record. -/
theorem jointCut_truncate_support {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) (w : List ℕ) :
    (truncateSpine (endpointDepth c d) ω).particles w≠.inl () ↔ w∈endpointParticles c d := by
  have hs := jointCut_slot h
  change spine ω.1 (endpointDepth c d+1)=_ at hs
  simp [truncateSpine,hs,jointCut_particles h]

/-- Distinct original words for all particles, including at a repeated lattice site. -/
def endpointWord (c d : SpatialCutPrefix) : c.1.parents ⊕ d.1.parents → List ℕ
  | .inl w => w.val
  | .inr w => c.1.exitWord++w.val

/-- No two component coordinates give the same original particle word. -/
theorem endpointWord_injective (c d : SpatialCutPrefix) : Function.Injective (endpointWord c d) := by
  rintro (u | u) (v | v) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (((c.1.rootSide _).mp u.property).2 ⟨_,h.symm⟩).elim
  · exact (((c.1.rootSide _).mp v.property).2 ⟨_,h⟩).elim
  · exact congrArg Sum.inr (Subtype.ext (List.append_cancel_left h))

/-- On real particles the full physical site of the forward chart is read directly from the original steps. -/
theorem jointCut_sites {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    (∀ u∈c.1.parents, position 0 ω.2 u=position 0 c.directions u) ∧
    (∀ v∈d.1.parents, position 0 ω.2 (c.1.exitWord++v)=position c.arrivalSite d.directions v) := by
  refine ⟨fun u hu ↦ c.position_rootSide h.2 _ ((c.1.rootSide _).mp hu).1,?_⟩
  intro v hv
  rw [c.continuation_position,c.position_rootSide h.2 _ c.1.legal,position_with_origin,position_with_origin (c.arrivalSite)]
  exact congrArg (_+·) (d.position_rootSide h.1 _ ((d.1.rootSide _).mp hv).1)

/-- The old family sizes, including the final vacant slot, at every chart particle. -/
theorem jointCut_degrees {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    (∀ u∈c.1.parents, kestenDegree ω.1 u=c.1.degree u) ∧
    (∀ v∈d.1.parents, kestenDegree ω.1 (c.1.exitWord++v)=d.1.degree v) := by
  refine ⟨h.2.1.2,?_⟩
  intro v hv
  rw [← h.1.1.2 v hv]
  have hit : c.1.exitWord++v=spine ω.1 (c.1.exitWord.length+v.length) ↔ v=spine (c.continuation ω).1 v.length := by
    rw [← c.continuation_spine h.2,List.append_right_inj]
  simp only [kestenDegree,List.length_append,hit]
  rfl

end BRW.Simplified
