module

public import BRW.SimplifiedEndpointIncidences

@[expose] public section

/-! Enumerating the full set of stars and the full set of directed particle
incidences on the two ordinary components, with both replacement leaves
present. The coordinates retain multiplicities even at equal sites. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (WordAdjacent)
open BRW.Cut (SpatialCutPrefix.wordAdjacent_append)

/-- Equivalence of two enumerations of the very same records, when both enumerations distinguish every record. -/
def recordEquiv {α β γ : Type*} (f : α → γ) (g : β → γ)
    (hi : Function.Injective f) (hj : Function.Injective g)
    (h : ∀ u, (∃ a, f a=u) ↔ ∃ b, g b=u) : α ≃ β where
  toFun a := ((h _).mp ⟨a,rfl⟩).choose
  invFun b := ((h _).mpr ⟨b,rfl⟩).choose
  left_inv a := hi ((((h _).mpr ⟨_,rfl⟩).choose_spec).trans (((h _).mp ⟨a,rfl⟩).choose_spec))
  right_inv b := hj ((((h _).mp ⟨_,rfl⟩).choose_spec).trans (((h _).mpr ⟨b,rfl⟩).choose_spec))

/-- Coordinates assigned by the enumeration equivalence have the specified original record. -/
theorem recordEquiv_spec {α β γ : Type*} (f : α → γ) (g : β → γ) (hi hj h) (a : α) :
    g (recordEquiv f g hi hj h a)=f a := ((h _).mp ⟨a,rfl⟩).choose_spec

/-- Encode a particle in either component by a tagged nonempty word. -/
def starWord (c f : SpatialCutPrefix) : PrefixStar c ⊕ PrefixStar f → List ℕ
  | .inl w => 0::w.val
  | .inr w => 1::w.val

/-- Every pooled star has exactly one component and its positive-degree particle word. -/
def poolStarEquiv (c f : SpatialCutPrefix) : PrefixStar c ⊕ PrefixStar f ≃ Star (pooledVertices c f : Set _) := by
  refine recordEquiv (starWord c f) Subtype.val ?_ Subtype.val_injective ?_
  · rintro (a | a) (b | b) he <;> simp [starWord] at he ⊢ <;> exact Subtype.ext he
  · intro w
    constructor
    · rintro ⟨s,rfl⟩
      cases s with
      | inl s => exact ⟨⟨_,(tagged_star c f 0 c (fun u ↦ (pooled_mem c f u).1) _).mpr s.property⟩,rfl⟩
      | inr s => exact ⟨⟨_,(tagged_star c f 1 f (fun u ↦ (pooled_mem c f u).2) _).mpr s.property⟩,rfl⟩
    · rintro ⟨⟨w,hm,hs⟩,rfl⟩
      rcases mem_union.mp hm with h | h <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      · exact ⟨.inl ⟨a,(tagged_star c f 0 c (fun u ↦ (pooled_mem c f u).1) _).mp ⟨hm,hs⟩⟩,rfl⟩
      · exact ⟨.inr ⟨a,(tagged_star c f 1 f (fun u ↦ (pooled_mem c f u).2) _).mp ⟨hm,hs⟩⟩,rfl⟩

/-- The pooled star equivalence simply prefixes its component tag. -/
theorem poolStar_word (c f : SpatialCutPrefix) (s) : (poolStarEquiv c f s).val=starWord c f s := by
  unfold poolStarEquiv; apply recordEquiv_spec

/-- Both words of a pooled directed incidence receive the same tag. -/
def tagWords (k : ℕ) (q : List ℕ × List ℕ) : List ℕ × List ℕ := (k::q.1,k::q.2)

/-- All directed incidences of the two components before gluing either sterile leaf. -/
def poolWords (c f : SpatialCutPrefix) : ComponentPort c ⊕ ComponentPort f → List ℕ × List ℕ
  | .inl q => tagWords 0 (componentWords c q)
  | .inr q => tagWords 1 (componentWords f q)

/-- An actual edge in the pooled word tree has both ends in one component, including at either component root. -/
theorem tag_adj_component {c f : SpatialCutPrefix} {k : ℕ} {u v : List ℕ}
    (hv : v∈pooledVertices c f) (h : WordAdjacent (k::u) v) :
    ∃ w, v=k::w ∧ WordAdjacent u w := by
  rcases mem_union.mp hv with hv | hv <;> obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  all_goals
    have aux (j : ℕ) (w : List ℕ) (hh : WordAdjacent (k::u) (j::w)) : k=j := by
      rcases hh with ⟨_,he⟩ | ⟨_,he⟩
      · cases u <;> simp_all
      · cases w <;> simp_all
    obtain rfl := aux _ _ h
    exact ⟨_,rfl,(SpatialCutPrefix.wordAdjacent_append [_] ..).mp h⟩

/-- Each addressed incidence, including either half of the cut, corresponds to exactly one terminal in the ordinary forest. -/
def poolPortEquiv (c f : SpatialCutPrefix) : ComponentPort c ⊕ ComponentPort f ≃ Terminal (pooledVertices c f : Set _) := by
  refine recordEquiv (poolWords c f) incidenceWords ?_ incidenceWords_injective ?_
  · rintro (a | a) (b | b) he <;> simp [poolWords,tagWords] at he ⊢
    · exact componentWords_injective _ (Prod.ext he.1 he.2)
    · exact componentWords_injective _ (Prod.ext he.1 he.2)
  · rintro ⟨u,v⟩
    rw [terminal_words_iff]
    have lift (k : ℕ) (a : SpatialCutPrefix) (hm : ∀ w, k::w∈pooledVertices c f ↔ w∈ordinaryTree a.1.degree) (x y : List ℕ) :
        (∃ q, componentWords a q=(x,y)) ↔
          k::x∈pooledVertices c f ∧ IsStar (pooledVertices c f) (k::x) ∧ k::y∈pooledVertices c f ∧ WordAdjacent (k::x) (k::y) := by
      rw [componentWords_range]
      have hs := tagged_star c f k a hm x
      have he : WordAdjacent (k::x) (k::y) ↔ WordAdjacent x y := SpatialCutPrefix.wordAdjacent_append [k] x y
      exact ⟨fun h ↦ ⟨((hs.mpr ⟨h.1,h.2.1⟩).1),((hs.mpr ⟨h.1,h.2.1⟩).2),(hm _).mpr h.2.2.1,he.mpr h.2.2.2⟩,
        fun h ↦ ⟨(hs.mp ⟨h.1,h.2.1⟩).1,(hs.mp ⟨h.1,h.2.1⟩).2,(hm _).mp h.2.2.1,he.mp h.2.2.2⟩⟩
    constructor
    · rintro ⟨(q | q),he⟩ <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      · exact (lift 0 c (fun w ↦ (pooled_mem c f w).1) ..).mp ⟨q,rfl⟩
      · exact (lift 1 f (fun w ↦ (pooled_mem c f w).2) ..).mp ⟨q,rfl⟩
    · rintro ⟨hu,hs,hv,he⟩
      rcases mem_union.mp hu with h | h <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;>
        obtain ⟨y,rfl,_⟩ := tag_adj_component hv he
      · obtain ⟨q,hq⟩ := (lift 0 c (fun w ↦ (pooled_mem c f w).1) ..).mpr ⟨hu,hs,hv,he⟩
        exact ⟨.inl q,congrArg (tagWords 0) hq⟩
      · obtain ⟨q,hq⟩ := (lift 1 f (fun w ↦ (pooled_mem c f w).2) ..).mpr ⟨hu,hs,hv,he⟩
        exact ⟨.inr q,congrArg (tagWords 1) hq⟩

/-- The terminal returned by the pooled incidence correspondence has both prescribed word coordinates. -/
theorem poolPort_words (c f : SpatialCutPrefix) (t) : incidenceWords (poolPortEquiv c f t)=poolWords c f t := by
  unfold poolPortEquiv; apply recordEquiv_spec

end BRW.Simplified
