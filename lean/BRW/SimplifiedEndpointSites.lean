module

public import BRW.SimplifiedEndpointCoordinates
public import BRW.SimplifiedVacantNetwork

@[expose] public section

/-! The native star/terminal arrays, read at actual particle addresses,
and their positions and carrier maps under the facing-leaf coordinate change. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Original untagged word carrying each of the star names. -/
def originalStarWord (c d : SpatialCutPrefix) : EndpointStars c d → List ℕ
  | .inl u => u.val
  | .inr u => c.1.exitWord++u.val

/-- Forward chart for every original star, on the uncut sample. -/
def nativeStarEquiv {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    EndpointStars c d ≃ (vacantNetwork ω (endpointDepth c d)).Stars := by
  refine recordEquiv (originalStarWord c d) Subtype.val ?_ Subtype.val_injective ?_
  · rintro (u | u) (v | v) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (((c.1.rootSide _).mp u.property.1).2 ⟨_,he.symm⟩).elim
    · exact (((c.1.rootSide _).mp v.property.1).2 ⟨_,he⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (List.append_cancel_left he))
  · intro w
    have deg := jointCut_degrees h
    constructor
    · rintro ⟨u,rfl⟩
      cases u with
      | inl u => exact ⟨⟨_,vacantNetwork_vertices h ▸ Or.inl u.property.1,show 0<kestenDegree ω.1 u.val by rw [deg.1 _ u.property.1]; exact u.property.2⟩,rfl⟩
      | inr u => exact ⟨⟨_,vacantNetwork_vertices h ▸ Or.inr ⟨_,u.property.1,rfl⟩,show 0<kestenDegree ω.1 (c.1.exitWord++u.val) by rw [deg.2 _ u.property.1]; exact u.property.2⟩,rfl⟩
    · rintro ⟨⟨w,hw,hp⟩,rfl⟩
      rw [vacantNetwork_vertices h] at hw
      rcases hw with hw | ⟨u,hu,rfl⟩
      · exact ⟨.inl ⟨_,hw,(deg.1 _ hw) ▸ hp⟩,rfl⟩
      · exact ⟨.inr ⟨_,hu,(deg.2 _ hu) ▸ hp⟩,rfl⟩

/-- Forward chart for the original incidence space; truth on this space is reversal of the two untagged words. -/
def nativePortEquiv {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    EndpointPorts c d ≃ (vacantNetwork ω (endpointDepth c d)).Ends := by
  refine recordEquiv (originalWords c d) Subtype.val (originalWords_injective c d) Subtype.val_injective ?_
  rintro ⟨a,b⟩
  rw [originalWords_range h]
  exact ⟨fun hp ↦ ⟨⟨_,by rw [← vacantNetwork_vertices h] at hp; exact hp⟩,rfl⟩,
    fun ⟨u,he⟩ ↦ by rcases u with ⟨⟨x,y⟩,hu⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; rw [← vacantNetwork_vertices h]; exact hu⟩

/-- Reading the native star gives exactly its original untagged address. -/
theorem nativeStar_word {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) (s) :
    (nativeStarEquiv h s).val=originalStarWord c d s := by unfold nativeStarEquiv; apply recordEquiv_spec

/-- Reading the native terminal gives its original untagged pair of particle addresses. -/
theorem nativePort_words {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) (q) :
    (nativePortEquiv h q).val=originalWords c d q := by unfold nativePortEquiv; apply recordEquiv_spec

/-- The first original endpoint of a port is its star carrier. -/
theorem original_carrier (c d : SpatialCutPrefix) (q) :
    originalStarWord c d (endpointCarrier c d q)=(originalWords c d q).1 := by
  rcases q with (q | ⟨⟩) | (q | ⟨⟩) <;> rfl

/-- Reading the carrier in the pooled chart commutes with tracing it back to the endpoint star. -/
theorem endpointPort_carrier (c d : SpatialCutPrefix) (q) :
    (endpointPortEquiv c d q).carrier=endpointStarEquiv c d (endpointCarrier c d q) := by
  let f := reversePrefix d (facingStep c)
  have fst {T : Set (List ℕ)} (u : Terminal T) : u.carrier.val=(incidenceWords u).1 := by
    rcases u with ⟨⟨w,b⟩,h⟩; cases b <;> rfl
  apply Subtype.ext
  rw [fst]
  change (incidenceWords (poolPortEquiv c f _)).1=(poolStarEquiv c f _).val
  rw [poolPort_words,poolStar_word]
  rcases q with (q | ⟨⟩) | (q | ⟨⟩) <;> first | rfl | exact congrArg (List.cons 1) (reroot_root_word d (facingStep c)).symm

/-- Reversal and both replacements preserve each star's original physical site. -/
theorem endpointStar_site {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (s) :
    pooledSite z c (reversePrefix d (facingStep c)) (endpointStarEquiv c d s).val=
      position 0 ω.2 (originalStarWord c d s) := by
  change pooledSite z c _ (poolStarEquiv c _ _).val=_
  rw [poolStar_word]
  cases s with
  | inl u => exact ((jointCut_sites h).1 _ u.property.1).symm
  | inr u =>
    rw [← hz]
    exact (reversePrefix_sites d (facingStep c) c.arrivalSite u.property.1).trans ((jointCut_sites h).2 _ u.property.1).symm

/-- Both spatial endpoints of every terminal agree, including the two halves which use newly inserted leaves on the ordinary side. -/
theorem endpointPort_sites {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (q) :
    let S := pooledSite z c (reversePrefix d (facingStep c))
    let t := endpointPortEquiv c d q
    t.site S=position 0 ω.2 (originalWords c d q).1 ∧ t.toward S=position 0 ω.2 (originalWords c d q).2 := by
  let f := reversePrefix d (facingStep c)
  let S := pooledSite z c f
  have face := (reversed_facing_iff z c d).mpr hz
  have toward {T : Set (List ℕ)} (u : Terminal T) : u.toward S=S (incidenceWords u).2 := by
    rcases u with ⟨⟨w,b⟩,hp⟩; cases b <;> rfl
  constructor
  · change S (endpointPortEquiv c d q).carrier.val=_
    rw [endpointPort_carrier,← original_carrier]
    exact endpointStar_site h hz _
  · rw [toward]
    change S (incidenceWords (poolPortEquiv c f _)).2=_
    rw [poolPort_words]
    rcases q with (q | ⟨⟩) | (q | ⟨⟩)
    · exact ((jointCut_sites h).1 _ (prefix_edge_vertices q.property.2).2).symm
    · change c.arrivalSite=position 0 ω.2 (c.1.exitWord++[])
      rw [List.append_nil]; exact (c.position_rootSide h.2 _ c.1.legal).symm
    · change position z f.directions (reverseAddress d.1.exitWord q.val.2)=_
      rw [← hz]
      exact (reversePrefix_sites d (facingStep c) c.arrivalSite (prefix_edge_vertices q.property.2).2).trans ((jointCut_sites h).2 _ (prefix_edge_vertices q.property.2).2).symm
    · exact face.1.symm.trans ((jointCut_sites h).1 _ (slotStar c).property.1).symm

end BRW.Simplified
