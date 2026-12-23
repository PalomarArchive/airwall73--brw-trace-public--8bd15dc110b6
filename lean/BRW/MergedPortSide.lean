module

public import BRW.MergedPortRead
public import BRW.MergedStarWindows

@[expose] public section

/-! For each cut before the owner of the vacant slot, *all* terminals
on its root side, including unmatched ones and the tip at the other
end of the cut, were already present. This requires no limit argument. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Merged.Ports
open Simplified Cut BRW.Merged.Star
open BRW.Cut (WordAdjacent SpatialCutPrefix.wordTerminalRecord)
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
    (X : Mix ω n) (i : Fin n)

theorem neighbour_kept {u v : List ℕ} (ha : WordAdjacent u v)
    (hu : ¬ spine ω.1 (i.val+1) <+: u) : ¬ spine ω.1 (n+1) <+: v := by
  intro hv
  apply hu
  have hp := (spine_prefix _ (Nat.succ_le_succ i.isLt.le)).trans hv
  rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact hp.trans (List.dropLast_prefix _)
  · apply List.prefix_of_prefix_length_le hp (List.dropLast_prefix _)
    have := hv.length_le
    have := i.isLt
    simp only [length_spine,List.length_dropLast] at *
    omega

theorem on_side_port (u : Terminal (T ω))
    (hu : u.carrier ∈ rootSideStars ω.1 i) :
    ∃ q : (G ω n).Ends, toPort q = u := by
  let r := SpatialCutPrefix.wordTerminalRecord (kestenDegree ω.1) u
  have hn : ¬spine ω.1 (i.val+1) <+: (address ω u).1 := by rw [address_owner]; exact hu
  have ht : (address ω u).1 ∈ (G ω n).vertices :=
    ⟨r.1.property.1,fun hp ↦ hn ((spine_prefix _ (Nat.succ_le_succ i.isLt.le)).trans hp)⟩
  have hv : (address ω u).2 ∈ (G ω n).vertices :=
    ⟨r.2.property.1,neighbour_kept i r.2.property.2 hn⟩
  let q : (G ω n).Ends := ⟨address ω u,ht,hv,
    (positive (ω := ω) r.1.property.1).mp r.1.property.2,r.2.property.2⟩
  exact ⟨q,address_injective ω (address_toPort q)⟩

theorem from_side (hx : Function.Injective X.1) {u : BRW.Star (T ω)}
    (h : X.1 (.inl u) ∈ kestenRootSide ω.1 X.1 i) : u ∈ rootSideStars ω.1 i := by
  obtain ⟨v,hv,he⟩ := h
  exact (Sum.inl.inj (hx he)) ▸ hv

theorem beyond_same (hx : Function.Injective X.1) (s : ℝ) :
    beyond (before ω n X) (kestenRootSide ω.1 X.1 i) s ↔
      beyond (after ω n X) (kestenRootSide ω.1 X.1 i) s := by
  constructor
  · rintro (⟨v,hv,hm,he⟩|⟨u,hu,hm,he⟩)
    · exact Or.inl ⟨v,stars_subset X hv,hm,he⟩
    · exact Or.inr ⟨u,ports_subset X hu,hm,he⟩
  · rintro (⟨_,⟨v,rfl⟩,hm,he⟩|⟨_,⟨u,rfl⟩,hm,he⟩)
    · have hs := from_side X i hx (u := v) hm
      let q : (G ω n).Stars := ⟨v.val,⟨v.property.1,
        fun hp ↦ hs ((spine_prefix _ (Nat.succ_le_succ i.isLt.le)).trans hp)⟩,
        (positive (ω := ω) v.property.1).mp v.property.2⟩
      exact Or.inl ⟨_,⟨q,rfl⟩,hm,he⟩
    · have hs := from_side X i hx (u := u.carrier) hm
      obtain ⟨q,rfl⟩ := on_side_port i u hs
      exact Or.inr ⟨_,⟨q,record X q⟩,hm,he⟩

end BRW.Merged.Ports
