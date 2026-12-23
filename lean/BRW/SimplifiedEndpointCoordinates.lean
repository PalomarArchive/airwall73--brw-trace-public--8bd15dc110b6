module

public import BRW.SimplifiedEndpointCharts
public import BRW.SimplifiedEndpointParticles

@[expose] public section

/-! Coordinates of stars and incidences in the forward endpoint tree.
The old edge across the cut has two records with opposite particle
addresses. All other records stay within their original component. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (WordAdjacent)
open BRW.Cut (SpatialCutPrefix.wordAdjacent_append)

/-- The two real star populations, before the far side is reversed. -/
abbrev EndpointStars (c d : SpatialCutPrefix) := PrefixStar c ⊕ PrefixStar d

/-- Incidences of both internal trees and the two ends of their one connecting edge. -/
abbrev EndpointPorts (c d : SpatialCutPrefix) := ComponentPort c ⊕ ComponentPort d

/-- Original carrier and neighbouring particles for each addressed incidence. -/
def endpointEnds (c d : SpatialCutPrefix) : EndpointPorts c d → (c.1.parents ⊕ d.1.parents) × (c.1.parents ⊕ d.1.parents)
  | .inl (.inl q) => (.inl ⟨q.val.1,(prefix_edge_vertices q.property.2).1⟩,.inl ⟨q.val.2,(prefix_edge_vertices q.property.2).2⟩)
  | .inr (.inl q) => (.inr ⟨q.val.1,(prefix_edge_vertices q.property.2).1⟩,.inr ⟨q.val.2,(prefix_edge_vertices q.property.2).2⟩)
  | .inl (.inr _) => (.inl ⟨_,(slotStar c).property.1⟩,.inr ⟨[],(componentRoot d).property.1⟩)
  | .inr (.inr _) => (.inr ⟨[],(componentRoot d).property.1⟩,.inl ⟨_,(slotStar c).property.1⟩)

/-- Read the true star carrier of an incidence without exposing plane order. -/
def endpointCarrier (c d : SpatialCutPrefix) : EndpointPorts c d → EndpointStars c d
  | .inl (.inl q) => .inl ⟨q.val.1,(prefix_edge_vertices q.property.2).1,q.property.1⟩
  | .inr (.inl q) => .inr ⟨q.val.1,(prefix_edge_vertices q.property.2).1,q.property.1⟩
  | .inl (.inr _) => .inl (slotStar c)
  | .inr (.inr _) => .inr (componentRoot d)

/-- Recover the full plane addresses of an original incidence. -/
def originalWords (c d : SpatialCutPrefix) (t : EndpointPorts c d) : List ℕ × List ℕ :=
  Prod.map (endpointWord c d) (endpointWord c d) (endpointEnds c d t)

/-- The port labels distinguish all actual directed particle pairs, including multiple visits to one site. -/
theorem originalWords_injective (c d : SpatialCutPrefix) : Function.Injective (originalWords c d) := by
  have hi := (endpointWord_injective c d).prodMap (endpointWord_injective c d)
  intro t u he
  have e := hi he
  rcases t with (q | ⟨⟩) | (q | ⟨⟩) <;> rcases u with (r | ⟨⟩) | (r | ⟨⟩) <;>
    simp [endpointEnds,Subtype.ext_iff] at e ⊢ <;> exact Prod.ext e.1 e.2

/-- For a joint endpoint cylinder these are all and only the actual ordered star incidences on retained particles. -/
theorem originalWords_range {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) (a b : List ℕ) :
    (∃ q, originalWords c d q=(a,b)) ↔ a∈endpointParticles c d ∧ b∈endpointParticles c d ∧
      0<kestenDegree ω.1 a ∧ WordAdjacent a b := by
  have nr (u : List ℕ) (hu : u∈c.1.parents) : u∈endpointParticles c d := Or.inl hu
  have fr (v : List ℕ) (hv : v∈d.1.parents) : c.1.exitWord++v∈endpointParticles c d := Or.inr ⟨v,hv,rfl⟩
  have same (C : SpatialCutPrefix) {u v : List ℕ} (hu : u∈C.1.parents) (hv : v∈C.1.parents) :
      WordAdjacent u v ↔ s(u,v)∈prefixEdges C := by rw [prefix_edge_iff]; simp [WordAdjacent,hu,hv]
  have cross {u v : List ℕ} (hu : u∈c.1.parents) (hv : v∈d.1.parents) :
      WordAdjacent u (c.1.exitWord++v) ↔ u=c.1.exitWord.dropLast ∧ v=[] :=
    c.across_cut_iff ⟨u,hu⟩ ⟨v,((d.1.rootSide_exact h.1.1 _).mp hv).1⟩
  have deg := jointCut_degrees h
  have hr : []∈d.1.parents := (componentRoot d).property.1
  have hm := (slotStar c).property
  constructor
  · rintro ⟨(q | ⟨⟩) | (q | ⟨⟩),he⟩ <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · have hv := prefix_edge_vertices q.property.2
      exact ⟨nr _ hv.1,nr _ hv.2,(deg.1 _ hv.1) ▸ q.property.1,(same _ hv.1 hv.2).mpr q.property.2⟩
    · exact ⟨nr _ hm.1,fr _ hr,(deg.1 _ hm.1) ▸ hm.2,(cross hm.1 hr).mpr ⟨rfl,rfl⟩⟩
    · have hv := prefix_edge_vertices q.property.2
      exact ⟨fr _ hv.1,fr _ hv.2,(deg.2 _ hv.1) ▸ q.property.1,(SpatialCutPrefix.wordAdjacent_append _ ..).mpr ((same _ hv.1 hv.2).mpr q.property.2)⟩
    · exact ⟨fr _ hr,nr _ hm.1,(deg.2 _ hr) ▸ (componentRoot d).property.2,Or.symm ((cross hm.1 hr).mpr ⟨rfl,rfl⟩)⟩
  · rintro ⟨ha,hb,hp,he⟩
    rcases ha with ha | ⟨u,hu,rfl⟩ <;> rcases hb with hb | ⟨v,hv,rfl⟩
    · exact ⟨.inl (.inl ⟨(a,b),(deg.1 _ ha) ▸ hp,(same _ ha hb).mp he⟩),rfl⟩
    · obtain ⟨rfl,rfl⟩ := (cross ha hv).mp he
      exact ⟨.inl (.inr ()),rfl⟩
    · have hc := (cross hb hu).mp (Or.symm he)
      obtain ⟨rfl,rfl⟩ := hc
      exact ⟨.inr (.inr ()),rfl⟩
    · exact ⟨.inr (.inl ⟨(u,v),(deg.2 _ hu) ▸ hp,(same _ hu hv).mp ((SpatialCutPrefix.wordAdjacent_append _ ..).mp he)⟩),rfl⟩

/-- The original far root becomes the owner of the second facing leaf. -/
theorem reroot_root_word (d : SpatialCutPrefix) (t : Dir starDim) :
    reverseAddress d.1.exitWord []=(reversePrefix d t).1.exitWord.dropLast := by
  obtain ⟨k,r,he⟩ := List.exists_cons_of_ne_nil d.1.exit_nonempty
  rw [(reversePrefix_spec d t).1,he,List.reverse_cons,List.dropLast_concat]
  simpa using reverseAddress_owner [] r k

/-- Relabel all original stars in pooled coordinates. -/
def endpointStarEquiv (c d : SpatialCutPrefix) :
    EndpointStars c d ≃ Star (pooledVertices c (reversePrefix d (facingStep c)) : Set _) :=
  ((Equiv.refl _).sumCongr (rerootStar d (facingStep c))).trans (poolStarEquiv ..)

/-- Relabel every original port; the two halves of the removed edge go to the two parent terminals pointing at replacement leaves. -/
def endpointPortEquiv (c d : SpatialCutPrefix) :
    EndpointPorts c d ≃ Terminal (pooledVertices c (reversePrefix d (facingStep c)) : Set _) :=
  ((Equiv.refl _).sumCongr ((rerootPort d (facingStep c)).sumCongr (Equiv.refl Unit))).trans (poolPortEquiv ..)

end BRW.Simplified
