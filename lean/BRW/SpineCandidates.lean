module

public import BRW.CuttingStatement

@[expose] public section

/-! Every spine term used on the left of Proposition 3.6 is an observed
candidate crossing its own root side, simultaneously at all spine levels. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

variable {T : Set (List ℕ)}

private theorem truePair_candidate {d : ℕ} (S : List ℕ → Site d) (hr : [] ∈ T)
    (hf : ∀ b, (bondTerminals T S b).Finite) (f : TreeNames T) (M : BondDraw T S)
    (hkeep : ∀ b, treeTruePairs T S hf b ⊆ M b) {t u : Terminal T}
    (h : TruePair t u) (hne : t.site S ≠ t.toward S) :
    (if (namedTerminal S f t).site = (bondEnds (namedTerminal S f t).bond).1
      then (namedTerminal S f t, namedTerminal S f u)
      else (namedTerminal S f u, namedTerminal S f t)) ∈ (observeDraw S hr f M).pairs := by
  let b := t.bond S
  let : ∀ b, Fintype (LeftTerminal T S b) := fun b ↦ leftTerminalFintype T S b (hf b)
  let : ∀ b, Fintype (RightTerminal T S b) := fun b ↦ rightTerminalFintype T S b (hf b)
  obtain ⟨l, r, ho⟩ := orient_opposite (b := b) (h.opposite S) rfl hne
  rw [namedTerminal_bond]
  change (if t.site S = (bondEnds b).1 then _ else _) ∈ _
  have hpair (hlr : TruePair l.val r.val) :
      (namedTerminal S f l.val, namedTerminal S f r.val) ∈ (observeDraw S hr f M).pairs := by
    have hp : (l,r) ∈ M b := hkeep b ((mem_bondTruePairs T S b).2 hlr)
    exact ⟨(l.val,r.val), ⟨b,(l,r),hp,rfl⟩, rfl⟩
  rcases ho with ⟨hlt, hru⟩ | ⟨hlu, hrt⟩
  · have hleft : t.site S = (bondEnds b).1 := hlt ▸ l.property.2
    rw [ite_eq_left hleft]
    simpa only [hlt, hru] using hpair (hlt ▸ hru ▸ h)
  · have hright : t.site S ≠ (bondEnds b).1 := hrt ▸ r.property.2
    rw [ite_eq_right hright]
    simpa only [hlu, hrt] using hpair (hlu ▸ hrt ▸ h.symm)

theorem mem_kestenRootSide_iff (ω : KestenSample) (f : TreeNames (kestenTree ω))
    (hf : Function.Injective f) (n : ℕ) (s : Star (kestenTree ω)) :
    f (.inl s) ∈ kestenRootSide ω f n ↔ s ∈ rootSideStars ω n := by
  constructor
  · rintro ⟨v, hv, he⟩
    exact (Sum.inl.inj (hf he)) ▸ hv
  · intro hs
    exact ⟨s, hs, rfl⟩

theorem namedSpineEdge_crossing_ae (ω : SpatialSample starDim)
    (hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite) :
    ∀ᵐ z ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf, ∀ n : ℕ,
      namedSpineEdge ω z.1 n ∈ crossing
        (observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) z.1 z.2)
        (kestenRootSide ω.1 z.1 n) := by
  filter_upwards [treeRandomization_good (kestenTree ω.1) (position 0 ω.2) hf] with z hz n
  refine ⟨truePair_candidate _ _ hf z.1 z.2 (fun b ↦ (hz.2 b).2)
    (spineTerminals_truePair ω.1 n)
    ((spineParentTerminal ω.1 n).site_adj_toward 0 ω.2).ne, ?_⟩
  have hp := (mem_kestenRootSide_iff ω.1 z.1 hz.1 n _).mpr (spineParent_mem_rootSideStars ω.1 n)
  have hc := mt (mem_kestenRootSide_iff ω.1 z.1 hz.1 n _).mp (spineChild_notMem_rootSideStars ω.1 n)
  unfold namedSpineEdge
  dsimp only
  split
  · exact Or.inl ⟨hp,hc⟩
  · exact Or.inr ⟨hp,hc⟩

/-- First sample the actual Kesten tree, then its auxiliary
names and completions. Both almost-sure quantifiers are explicit. -/
theorem kesten_spine_crossings_ae (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p starDim,
      ∃ hf : ∀ b, (bondTerminals (kestenTree ω.1) (position 0 ω.2) b).Finite,
        ∀ᵐ z ∂treeRandomization (kestenTree ω.1) (position 0 ω.2) hf, ∀ n : ℕ,
          namedSpineEdge ω z.1 n ∈ crossing
            (observeDraw (position 0 ω.2) (root_mem_ordinaryTree _) z.1 z.2)
            (kestenRootSide ω.1 z.1 n) :=
  (finite_bondTerminals_ae p starDim_gt (0 : Site starDim)).mono
    fun ω hf ↦ ⟨hf, namedSpineEdge_crossing_ae ω hf⟩

end BRW.Cut
