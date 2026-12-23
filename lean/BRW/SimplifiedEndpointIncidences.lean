module

public import BRW.SimplifiedEndpointPorts
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! Coordinate changes between a finite ordinary component and its actual
parent/child terminals. Terminal records use ordered pairs of particles;
the distinguished outgoing incidence ends at the added sterile leaf. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (WordAdjacent)
open private dropLast_append_right from BRW.ProofCuttingIdentity
open BRW.Cut (SpatialCutPrefix.wordAdjacent_append)

/-- The two words at a terminal, starting at its star. -/
def incidenceWords {T : Set (List ℕ)} (t : Terminal T) : List ℕ × List ℕ :=
  if t.val.2 then (t.val.1,t.val.1.dropLast) else (t.val.1.dropLast,t.val.1)

/-- Every directed incidence of a star is a unique parent or child terminal. -/
theorem terminal_words_iff (T : Set (List ℕ)) (u v : List ℕ) :
    (∃ t : Terminal T, incidenceWords t=(u,v)) ↔ u∈T ∧ IsStar T u ∧ v∈T ∧ WordAdjacent u v := by
  constructor
  · rintro ⟨⟨⟨w,b⟩,h⟩,he⟩
    cases b
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨h.1.2.2,h.1.parent_isStar,h.1.2.1,.inr ⟨h.1.1,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨h.1.2.1,h.2 rfl,h.1.2.2,.inl ⟨h.1.1,rfl⟩⟩
  · rintro ⟨hu,hs,hv,⟨hn,rfl⟩ | ⟨hn,rfl⟩⟩
    · exact ⟨childTerminal ⟨hn,hu,hv⟩ hs,rfl⟩
    · exact ⟨parentTerminal ⟨hn,hv,hu⟩,rfl⟩

/-- The child address and end bit are determined by the two ordered words. -/
theorem incidenceWords_injective {T : Set (List ℕ)} : Function.Injective (incidenceWords (T := T)) := by
  rintro ⟨⟨u,b⟩,hu⟩ ⟨⟨v,e⟩,hv⟩ h
  apply Subtype.ext
  have h₁ := List.length_pos_iff.mpr hu.1.1
  have h₂ := List.length_pos_iff.mpr hv.1.1
  cases b <;> cases e <;> simp only [incidenceWords,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at h ⊢
  · simp [h.2]
  · obtain ⟨h,h'⟩ := h; have := congrArg List.length h; have := congrArg List.length h'; simp only [List.length_dropLast] at *; omega
  · obtain ⟨h,h'⟩ := h; have := congrArg List.length h; have := congrArg List.length h'; simp only [List.length_dropLast] at *; omega
  · simp [h.1]

/-- Two true ends on the uncut word tree are precisely reversed directed incidences. -/
theorem truePair_iff_words {T : Set (List ℕ)} (t u : Terminal T) :
    TruePair t u ↔ incidenceWords t=(incidenceWords u).swap := by
  rcases t with ⟨⟨v,b⟩,hv⟩; rcases u with ⟨⟨w,e⟩,hw⟩
  have h₁ := List.length_pos_iff.mpr hv.1.1
  have h₂ := List.length_pos_iff.mpr hw.1.1
  cases b <;> cases e <;> simp [TruePair,incidenceWords,Prod.swap] <;> first
    | rintro rfl; rfl
    | intro h h'; have := congrArg List.length h; have := congrArg List.length h'
      simp only [List.length_dropLast] at *; omega

/-- All incidences on one ordinary component, separating its special sterile leaf from every real internal edge. -/
abbrev ComponentPort (c : SpatialCutPrefix) := PrefixPort c ⊕ Unit

/-- The actual two ordinary words of an incidence, with the designated leaf as target for the outgoing slot. -/
def componentWords (c : SpatialCutPrefix) : ComponentPort c → List ℕ × List ℕ
  | .inl q => q.val
  | .inr _ => (c.1.exitWord.dropLast,c.1.exitWord)

/-- Membership in the ordinary word tree is the disjoint union of the real particles and the special leaf. -/
theorem component_mem (c : SpatialCutPrefix) (w : List ℕ) :
    w∈ordinaryTree c.1.degree ↔ w∈c.1.parents ∨ w=c.1.exitWord := by
  change w∈(↑(ordinaryTree c.1.degree) : Set _) ↔ _
  rw [c.tree_vertices]; rfl

/-- Positive degree is exactly the star condition at a tagged word, with its component root treated like every other tagged particle. -/
theorem tagged_star (c f : SpatialCutPrefix) (k : ℕ) (a : SpatialCutPrefix)
    (hm : ∀ w, k::w∈pooledVertices c f ↔ w∈ordinaryTree a.1.degree) (w : List ℕ) :
    (k::w∈pooledVertices c f ∧ IsStar (pooledVertices c f) (k::w)) ↔ w∈a.1.parents ∧ 0<a.1.degree w := by
  constructor
  · rintro ⟨_,h | ⟨j,h⟩⟩
    · cases h
    · have he := (child_mem_ordinaryTree a.1.degree w j).mp ((hm _).mp h)
      have hp := Nat.zero_lt_of_lt he.2
      exact ⟨by by_contra hn; rw [a.1.zero_outside _ hn] at hp; omega,hp⟩
  · rintro ⟨hw,hp⟩
    have hl := ((a.1.rootSide _).mp hw).1
    exact ⟨(hm _).mpr hl,.inr ⟨0,(hm _).mpr ((child_mem_ordinaryTree ..).mpr ⟨hl,hp⟩)⟩⟩

/-- The extra sterile leaf has exactly one incoming incidence and cannot be confused with an internal target. -/
theorem componentWords_injective (c : SpatialCutPrefix) : Function.Injective (componentWords c) := by
  rintro (q | ⟨⟩) (v | ⟨⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have he : q.val.2=c.1.exitWord := congrArg Prod.snd h
    exact (c.notMem_parents_exit (he ▸ (prefix_edge_vertices q.property.2).2)).elim
  · have he : v.val.2=c.1.exitWord := (congrArg Prod.snd h).symm
    exact (c.notMem_parents_exit (he ▸ (prefix_edge_vertices v.property.2).2)).elim
  · rfl

/-- The component coordinates exhaust all actual neighbouring words at every positive-degree particle. -/
theorem componentWords_range (c : SpatialCutPrefix) (u v : List ℕ) :
    (∃ q, componentWords c q=(u,v)) ↔ u∈c.1.parents ∧ 0<c.1.degree u ∧ v∈ordinaryTree c.1.degree ∧ WordAdjacent u v := by
  have adj (a b : List ℕ) (ha : a∈c.1.parents) (hb : b∈c.1.parents) :
      s(a,b)∈prefixEdges c ↔ WordAdjacent a b := by rw [prefix_edge_iff]; simp [WordAdjacent,ha,hb]
  constructor
  · rintro ⟨q,h⟩
    cases q with
    | inl q =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hv := prefix_edge_vertices q.property.2
      exact ⟨hv.1,q.property.1,((c.1.rootSide _).mp hv.2).1,(adj _ _ hv.1 hv.2).mp q.property.2⟩
    | inr q =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨(slotStar c).property.1,(slotStar c).property.2,c.1.legal,.inr ⟨c.1.exit_nonempty,rfl⟩⟩
  · rintro ⟨hu,hp,hl,h⟩
    rcases (component_mem c v).mp hl with hv | rfl
    · exact ⟨.inl ⟨(u,v),hp,(adj _ _ hu hv).mpr h⟩,rfl⟩
    · rcases h with ⟨hn,he⟩ | ⟨_,rfl⟩
      · have hh := List.dropLast_append_getLast hn
        have pr : c.1.exitWord <+: u := by rw [← he]; exact ⟨_,hh⟩
        exact (((c.1.rootSide _).mp hu).2 pr).elim
      · exact ⟨.inr (),rfl⟩

end BRW.Simplified
