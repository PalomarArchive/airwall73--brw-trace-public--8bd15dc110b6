module

public import BRW.MergedLowTrials
public import BRW.MeanOccupation
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Dec23 §1.4. Particle recurrence at the origin, distinct from
recurrence of simple random walk on the trace. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal

namespace BRW.Merged.Low
open Five
open BRW.Five (sideAddress sideOrdinal)
open private spineAddress_eq sideOrdinal_ne_mark sideOrdinal_lt from BRW.ProofEmptyBondOccupation

variable {d : ℕ}

theorem side_position (ω : SpatialSample d) (i : ℕ) (w : List ℕ) :
    position 0 ω.2 (sideAddress ω.1.1 ⟨i,0⟩ w) =
      position (spatialSpine 0 ω i + dirVec (((input ω).2 i).2.2 [])) (((input ω).2 i).2.2) w := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [input,sides,sideAddress,spineAddress_eq,position_nil,position_child,spatialSpine]
  | append_singleton w j ih =>
    have he : sideAddress ω.1.1 ⟨i,0⟩ (w ++ [j]) = sideAddress ω.1.1 ⟨i,0⟩ w ++ [j] := by
      simp [sideAddress]
    rw [he,position_child,position_child,ih,← he]
    rfl

theorem successful_vertex (ω : SpatialSample d) (i : ℕ)
    (h : (input ω).2 i ∈ trial (path (input ω).1 i)) :
    ∃ v ∈ kestenTree ω.1, position 0 ω.2 v = 0 ∧ i ≤ v.length := by
  rw [path_eq] at h
  obtain ⟨hm,hz⟩ := h
  change 2 ≤ (ω.1.1 i).1 at hm
  rcases hz with h|⟨w,hw,hpos⟩
  · exact ⟨spine ω.1 i,spine_mem_kestenTree ω.1 i,h,(length_spine ..).symm.le⟩
  refine ⟨sideAddress ω.1.1 ⟨i,0⟩ w,?_,?_,?_⟩
  · have hl : 0 < (ω.1.1 i).1-1 := by omega
    simpa only [sideAddress,spineAddress_eq,input,sides,
      side_child_ordinaryTree ω.1 i _ (sideOrdinal_lt hl) (sideOrdinal_ne_mark _ _)] using hw
  · rw [side_position]
    exact Finset.mem_singleton.mp hpos
  · simp [sideAddress,spineAddress_eq]

variable [NeZero d]

theorem particle_recurrence (p : CriticalOffspring) (hd : d ≤ 4) :
    ∀ᵐ ω ∂spatialLaw p d, particleLocalTime 0 ω 0 = ∞ := by
  filter_upwards [successful_trials p hd] with ω h
  by_contra hn
  have hf := (localTime_lt_top_iff_finite_addresses 0 ω 0).mp (lt_top_iff_ne_top.mpr hn)
  obtain ⟨N,hN⟩ := (hf.image List.length).bddAbove
  obtain ⟨i,hi,he⟩ := h (N+1)
  obtain ⟨v,hv,hz,hl⟩ := successful_vertex ω i he
  exact (show N < v.length from hi.trans hl).not_ge (hN ⟨v,⟨hv,hz⟩,rfl⟩)

theorem particle_threshold (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p d, particleLocalTime 0 ω 0 = ∞ ↔ d ≤ 4 := by
  by_cases hd : d ≤ 4
  · exact (particle_recurrence p hd).mono fun _ h ↦ iff_of_true h hd
  filter_upwards [finite_particles_at_all_sites p (lt_of_not_ge hd) (0 : Site d)] with ω h
  exact iff_of_false ((localTime_lt_top_iff_finite_addresses 0 ω 0).mpr (h 0)).ne hd

end BRW.Merged.Low
