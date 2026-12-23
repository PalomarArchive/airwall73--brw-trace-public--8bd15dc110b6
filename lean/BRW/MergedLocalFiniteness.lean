module

public import BRW.MeanOccupation

@[expose] public section

/-! Consequences of Lemma 3.1 on one full-measure event, including
escape of the spatial spine in every dimension under consideration. -/

open MeasureTheory LatticeProb Filter

namespace BRW.Merged

theorem finite_boxes_and_escape {d : ℕ} [NeZero d] (p : CriticalOffspring)
    (hd : 5 ≤ d) (x : Site d) :
    ∀ᵐ ω ∂spatialLaw p d,
      (∀ Q : Finset (Site d),
        {w | w ∈ kestenTree ω.1 ∧ position x ω.2 w ∈ Q}.Finite) ∧
      (∀ y : Site d, Tendsto (fun n ↦ dist y (spatialSpine x ω n)) atTop atTop) := by
  filter_upwards [finite_particles_at_all_sites p hd x] with ω h
  have hf (Q : Finset (Site d)) :
      {w | w ∈ kestenTree ω.1 ∧ position x ω.2 w ∈ Q}.Finite := by
    apply (Q.finite_toSet.biUnion (fun v _ ↦ h v)).subset
    exact fun _ hw ↦ Set.mem_biUnion hw.2 ⟨hw.1,rfl⟩
  refine ⟨hf, fun y ↦ tendsto_atTop.2 fun r ↦ ?_⟩
  let Q := latticeCube y (max r 0)
  obtain ⟨N,hN⟩ := ((hf Q).image List.length).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  by_contra! hlt
  have hs : spatialSpine x ω n ∈ Q :=
    (mem_latticeCube_iff_dist_le y _ (le_max_right _ _)).mpr (hlt.le.trans (le_max_left _ _))
  exact hn.not_ge (hN ⟨spine ω.1 n, ⟨spine_mem_kestenTree _ _,hs⟩, length_spine _ _⟩)

end BRW.Merged
