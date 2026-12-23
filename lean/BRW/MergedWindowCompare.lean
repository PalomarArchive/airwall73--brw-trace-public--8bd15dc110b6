module

public import BRW.MergedPortComplete
public import BRW.MergedPortSide
public import BRW.MergedWindowTest

@[expose] public section

/-! Exact stabilization under the common draw, including disappearance
of the tail of the infinite sum. The truncation index may depend on the
entire tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut BRW.Merged.Star
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
  {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}
  (h : WindowTest Q t C Φ) (X : Mix ω n)

include h

theorem WindowTest.one (hc : Complete ω n Q) (hx : Function.Injective X.1) (i : Fin n) :
    Φ (vacantRayTest ω n i (short X)) = Φ (test ω (long X) i) := by
  let A := kestenRootSide ω.1 X.1 i
  let e := namedSpineEdge ω X.1 i
  have he : (vacantRayTest ω n i (short X)).edge = e := same_edge X i
  have ha : (vacantRayTest ω n i (short X)).rootSide = A := same_side X i
  change Φ ⟨before ω n X,(vacantRayTest ω n i (short X)).rootSide,
      (vacantRayTest ω n i (short X)).edge⟩ = Φ ⟨after ω n X,A,e⟩
  rw [he,ha]
  have hb : ∀ s, beyond (before ω n X) A s ↔ beyond (after ω n X) A s :=
    beyond_same X i hx
  by_cases hu : beyond (before ω n X) A t
  · exact (h.off _ _ _ hu).trans (h.off _ _ _ ((hb t).mp hu)).symm
  · have hd := hc.agree X
    exact h.same _ _ _ _ hd hb
      (hd.compare (valid_before X) (valid_after X) h.ht h.box hu ((hb t).not.mp hu))

theorem WindowTest.late (Y : TreeNames (T ω) × BondDraw (T ω) (site ω)) (i : ℕ)
    (hi : spatialSpine 0 ω i ∉ Q) : Φ (test ω Y i) = 0 := by
  have hd : t < dist (spatialSpine 0 ω i) 0 := by
    rw [dist_comm]
    exact lt_of_not_ge fun hh ↦ hi (h.box ((mem_latticeCube_iff_dist_le _ _ h.ht).mpr hh))
  let u := (spineParentTerminal ω.1 i).carrier
  apply h.off
  refine Or.inl ⟨_,⟨u,rfl⟩,⟨u,spineParent_mem_rootSideStars _ _,rfl⟩,?_⟩
  change t < dist (site ω (spineParentTerminal ω.1 i).carrier.val) 0
  rw [spineParentTerminal_carrier]
  exact hd

theorem WindowTest.pathwise (hc : Complete ω n Q) (hl : ∀ i ≥ n, spatialSpine 0 ω i ∉ Q)
    (hx : Function.Injective X.1) :
    (∑ i : Fin n, Φ (vacantRayTest ω n i (short X))) = ∑' i, Φ (test ω (long X) i) := by
  simp_rw [h.one X hc hx]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Φ (test ω (long X) j)) n]
  exact (tsum_eq_sum fun i hi ↦ h.late _ i (hl i (le_of_not_gt (mt mem_range.mpr hi)))).symm

end BRW.Merged.Ports
