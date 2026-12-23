module

public import BRW.MergedPooledRadius

@[expose] public section

/-! A crossing of the two components forces the second ordinary tree
to visit the closed cube of the first tree's radius. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified

variable [ambientStar : StarDimension] {z : Site starDim} {c f : SpatialCutPrefix}
  {T U : Ord.Sample starDim}

def meets (z : Site starDim) (r : ℝ≥0∞) (U : Ord.Sample starDim) :=
  ∃ w ∈ ordinaryTree U.1, ENNReal.ofReal (dist (position z U.2 w) 0) ≤ r

theorem second_site (hu : U ∈ f.ordinaryEvent) {X : PooledDraw z c f} (hi : Function.Injective X.1)
    (v : Star (pooledVertices c f : Set (List ℕ))) (hv : X.1 (.inl v) ∉ firstSide X)
    {r : ℝ≥0∞} (hr : ENNReal.ofReal (dist (pooledSite z c f v.val) 0) ≤ r) :
    meets z r U := by
  have hm : v.val ∈ pooledVertices c f := v.property.1
  rcases mem_union.mp hm with h|h
  · obtain ⟨w,_,hw⟩ := mem_image.mp h
    exact (hv ((side_tag hi v).mpr (by rw [← hw]; rfl))).elim
  obtain ⟨w,hw,he⟩ := mem_image.mp h
  have hh := (mem_prefixVertices f w).mp hw
  refine ⟨w,(Set.ext_iff.mp (f.ordinaryEvent_tree hu) w).mpr hh,?_⟩
  rw [← he] at hr
  simpa [pooledSite,prefix_position hu z w hh] using hr

theorem join_hit (ht : T ∈ c.ordinaryEvent) (hu : U ∈ f.ordinaryEvent)
    {X : PooledDraw z c f} (hi : Function.Injective X.1)
    (hj : (crossing (pooledObservation X) (firstSide X)).Nonempty) :
    meets z (Ord.radius T) U := by
  obtain ⟨_,⟨⟨a,b⟩,hm,rfl⟩,h⟩ := hj
  have ho := drawPairs_opposite X.2 hm
  rcases h with h|h
  · have hb := (tip_bound ht hi a h.1).2
    rw [ho.2.2] at hb
    exact second_site hu hi b.carrier h.2 hb
  · have hb := (tip_bound ht hi b h.1).2
    rw [← ho.2.1] at hb
    exact second_site hu hi a.carrier h.2 hb

theorem pooled_finite_pos (X : PooledDraw z c f) :
    (pooledObservation X).pairs.Finite ∧
    ∀ e ∈ (pooledObservation X).pairs, 0 < (pooledObservation X).conductance e := by
  let D := pooledObservation X
  let V := pooledVertices c f
  have hf : (Set.univ : Set (Terminal (V : Set _))).Finite := by
    apply ((V.finite_toSet.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).preimage
      Subtype.val_injective.injOn).subset
    intro u _
    exact ⟨u.property.1.2.1,Set.mem_univ _⟩
  have hd : D.terminals.Finite := by
    simpa only [Set.image_univ] using! hf.image (namedTerminal (pooledSite z c f) X.1)
  constructor
  · apply (hd.prod hd).subset
    rintro _ ⟨⟨a,b⟩,_,rfl⟩
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  · intro e he
    have h₁ : e.1 ∈ D.terminals := by
      obtain ⟨⟨a,b⟩,_,rfl⟩ := he
      exact ⟨a,rfl⟩
    have hs : (D.terminalsOn e.1.bond).Finite := hd.subset fun _ h ↦ h.1
    exact Nat.mul_pos (by decide) ((Set.ncard_pos hs).mpr ⟨e.1,h₁,rfl⟩)

end BRW.Merged.Star
