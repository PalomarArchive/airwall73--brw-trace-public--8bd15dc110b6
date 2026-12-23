module

public import BRW.MergedStarSpine
public import BRW.MergedStarPathLaw
public import BRW.OrdinaryStopping
import all BRW.OrdinaryStopping

@[expose] public section

/-! Each cut of the actual spine appears in some bounded window.
The bound includes the tips of unpaired terminals. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped ENNReal Classical

namespace BRW.Merged.Star
open Cut Five
open private step_dist from BRW.OrdinaryStopping

variable [ambientStar : StarDimension]

theorem adj_distance {x y : Site starDim} (ha : (lattice starDim).Adj x y) :
    dist x y ≤ 1 := by
  obtain ⟨i,h|h⟩ := ha
  · rw [h]
    simpa only [dirVec_eq_unit] using step_dist x (i,true)
  · rw [dist_comm,h]
    simpa only [dirVec_eq_unit] using step_dist y (i,true)

theorem bounded_radius {ω : SpatialSample starDim} (u : Draw ω)
    (hi : Function.Injective u.1) (n : ℕ)
    (hr : {w : List ℕ | w ∈ kestenTree ω.1 ∧ ¬spine ω.1 (n+1) <+: w}.Finite) :
    ∀ᶠ t : ℝ in atTop, ¬beyond (observed ω u) (kestenRootSide ω.1 u.1 n) t := by
  obtain ⟨B,hB⟩ := (hr.image (fun w ↦ dist (position 0 ω.2 w) 0)).bddAbove
  have hb (v : Star (kestenTree ω.1)) (h : u.1 (.inl v) ∈ kestenRootSide ω.1 u.1 n) :
      dist (position 0 ω.2 v.val) 0 ≤ B :=
    hB ⟨v.val,⟨v.property.1,(mem_kestenRootSide_iff _ _ hi _ _).mp h⟩,rfl⟩
  filter_upwards [eventually_ge_atTop (B+1)] with t ht
  rintro (⟨_,⟨v,rfl⟩,hv,h⟩|⟨_,⟨e,rfl⟩,he,h⟩)
  · exact h.not_ge ((hb v hv).trans (by linarith))
  · have hs : dist (e.site (position 0 ω.2)) 0 ≤ B := hb e.carrier he
    have hv := adj_distance (e.site_adj_toward 0 ω.2)
    rw [dist_comm] at hv
    rcases h with h|h
    · exact h.not_ge (hs.trans (by linarith))
    · exact h.not_ge ((dist_triangle _ (e.site (position 0 ω.2)) _).trans
        ((add_le_add hv hs).trans (by linarith)))

theorem bounded_posterior (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ᵐ x ∂posterior p D,
      ∀ n, ∀ᶠ t : ℝ in atTop, ¬ beyond D (sideAt x n) t := by
  filter_upwards [post_ae (realized p),posterior_data p,
    post_ae ((tree_law p).quasiMeasurePreserving.ae
      (Recurrence.spatial_spine_root_sides_finite_ae p starDim))] with D hr he hf
  filter_upwards [hr,he,hf] with x hx ho h n
  obtain ⟨_,u,hi,_,hu,hm⟩ := hx
  rw [← ho,hu,sideAt,hm]
  exact bounded_radius u hi n (h n)

theorem Spine.edge_injective {D : Observations starDim} {x : Sample} (h : Spine D x) :
    Function.Injective (edgeAt x) := by
  obtain ⟨v,hv,hs⟩ := h.steps
  intro i j he
  have e := congrArg ends he
  rcases (hs i).2.2 with a|a <;> rcases (hs j).2.2 with b|b <;>
    rw [a,b,Prod.mk.injEq] at e <;> have h₁ := hv e.1 <;> have h₂ := hv e.2 <;> omega

end BRW.Merged.Star
