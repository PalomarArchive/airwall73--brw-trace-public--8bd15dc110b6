module

public import BRW.MergedStarWindows
import all BRW.SpineCandidates

@[expose] public section

/-! On a single actual spine, its sides strictly increase, and a
retained step at level n forces n+1 distinct names into the box. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment
open private truePair_candidate from BRW.SpineCandidates

theorem sides_strict (g : KestenSample) (f : TreeNames (kestenTree g))
    (hf : Function.Injective f) : StrictMono (kestenRootSide g f) := by
  intro k l h
  refine Set.ssubset_def.mpr ⟨?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,fun he ↦ hs ((spine_prefix g (Nat.succ_le_succ h.le)).trans he),rfl⟩
  · intro hsub
    have hm := (mem_kestenRootSide_iff g f hf l _).mpr (spineParent_mem_rootSideStars g l)
    have hn := (mem_kestenRootSide_iff g f hf k _).mp (hsub hm)
    exact hn (by rw [spineParentTerminal_carrier]; exact spine_prefix g h)

variable [ambientStar : StarDimension]

def sideAt (x : Sample) (n : ℕ) := (mark n x).rootSide
def edgeAt (x : Sample) (n : ℕ) := (mark n x).edge

structure Spine (D : Observations starDim) (x : Sample) : Prop where
  nested : StrictMono (sideAt x)
  root : ∀ n, D.root ∈ sideAt x n
  stars : ∀ n, sideAt x n ⊆ Prod.fst '' D.stars
  edge : ∀ n, edgeAt x n ∈ D.pairs
  steps : ∃ v : ℕ → Name, Function.Injective v ∧ ∀ n, v n ∈ sideAt x n ∧
    v (n+1) ∉ sideAt x n ∧ (ends (edgeAt x n) = (v n,v (n+1)) ∨
      ends (edgeAt x n) = (v (n+1),v n))

theorem Realized.spine {x : Sample} (h : Realized x) : Spine (publicData x) x := by
  obtain ⟨hf,u,hi,hm,he,hmark⟩ := h
  have hs : sideAt x = kestenRootSide x.1.1 u.1 := funext fun n ↦
    congrArg CutMark.rootSide (hmark n)
  have hp (n : ℕ) : edgeAt x n = namedSpineEdge x.1 u.1 n :=
    congrArg CutMark.edge (hmark n)
  rw [he]
  constructor
  · rw [hs]
    exact sides_strict _ _ hi
  · intro n
    rw [hs]
    exact ⟨_,rootStar_mem_rootSideStars _ _,rfl⟩
  · intro n
    rw [hs]
    rintro _ ⟨s,_,rfl⟩
    exact ⟨_,⟨s,rfl⟩,rfl⟩
  · intro n
    rw [hp]
    exact truePair_candidate _ _ hf u.1 u.2 (fun b ↦ (hm b).2)
      (spineTerminals_truePair x.1.1 n)
      ((spineParentTerminal x.1.1 n).site_adj_toward 0 x.1.2).ne
  · let v := fun n ↦ u.1 (.inl ⟨BRW.spine x.1.1 n,spine_mem_kestenTree _ n,spine_isStar _ n⟩)
    refine ⟨v,?_,?_⟩
    · intro i j hij
      have hlen := congrArg (fun w : BRW.Star (kestenTree x.1.1) ↦ w.val.length)
        (Sum.inl.inj (hi hij))
      simpa only [length_spine] using hlen
    intro n
    have h₁ : u.1 (.inl (spineParentTerminal x.1.1 n).carrier) = v n :=
      congrArg u.1 (congrArg Sum.inl (Subtype.ext (spineParentTerminal_carrier _ _)))
    have h₂ : u.1 (.inl (spineChildTerminal x.1.1 n).carrier) = v (n+1) :=
      congrArg u.1 (congrArg Sum.inl (Subtype.ext (spineChildTerminal_carrier _ _)))
    rw [hs,hp,← h₁,← h₂]
    refine ⟨(mem_kestenRootSide_iff _ _ hi n _).mpr (spineParent_mem_rootSideStars _ _),
      mt (mem_kestenRootSide_iff _ _ hi n _).mp (spineChild_notMem_rootSideStars _ _),?_⟩
    unfold namedSpineEdge
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

variable {D : Observations starDim} {x : Sample}

theorem Spine.cross (h : Spine D x) (n : ℕ) :
    edgeAt x n ∈ crossing D (sideAt x n) := by
  obtain ⟨v,_,hv⟩ := h.steps
  obtain ⟨hi,ho,he⟩ := hv n
  refine ⟨h.edge n,?_⟩
  rcases he with he|he
  · left
    change (ends (edgeAt x n)).1 ∈ sideAt x n ∧ (ends (edgeAt x n)).2 ∉ sideAt x n
    rw [he]
    exact ⟨hi,ho⟩
  · right
    change (ends (edgeAt x n)).2 ∈ sideAt x n ∧ (ends (edgeAt x n)).1 ∉ sideAt x n
    rw [he]
    exact ⟨hi,ho⟩

theorem Spine.level_lt (h : Spine D x) (hl : Local D) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hk : ¬ beyond D (sideAt x n) t) : n < (box hl t).card := by
  obtain ⟨v,hi,hv⟩ := h.steps
  have hsub : (range (n+1)).image v ⊆ box hl t := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact inside_box hl ht (h.stars n) hk
      (h.nested.monotone (Nat.le_of_lt_succ (mem_range.mp hi)) (hv i).1)
  simpa [card_image_of_injective _ hi] using card_le_card hsub

end BRW.Merged.Star
