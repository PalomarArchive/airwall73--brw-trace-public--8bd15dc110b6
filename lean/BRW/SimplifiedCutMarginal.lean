module

public import BRW.SimplifiedPairPrefixes
public import BRW.SimplifiedSpineMoments
public import BRW.ProofGluingReconstruction
import all BRW.SimplifiedFiniteSpine
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! One directed bond of the finite two-tree count in §3.2. Summing the
unobserved bushes gives the Green kernel at the parent and one step to the
specified leaf. The root-side prefix can still be retained in full. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private position_with_origin directionVector_injective from BRW.ProofGluingReconstruction

/-- The child endpoint of a coded cut is the position of the actual spine at that depth. -/
theorem cut_arrival {c : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω ∈ c.kestenEvent) :
    spatialSpine 0 ω c.1.exitWord.length = c.arrivalSite := by
  change position 0 ω.2 _ = _
  rw [h.1.1]; exact c.position_rootSide h _ c.1.legal

/-- The mass of all cut prefixes with the given oriented bond, summed at every
depth on the original Kesten tree. -/
theorem cut_bond_mass (p : CriticalOffspring) (x y : Site starDim) :
    (∑' c : SpatialCutPrefix, if c.departureSite=x ∧ c.arrivalSite=y then c.weight p else 0) =
      srwGreen 0 x * srwMass 1 x y := by
  let A (n : ℕ) := {ω : SpatialSample starDim | spatialSpine 0 ω n=x} ∩ {ω | spatialSpine 0 ω (n+1)=y}
  let P (n : ℕ) (c : SpatialCutPrefix) := c.1.exitWord.length=n+1 ∧ c.departureSite=x ∧ c.arrivalSite=y
  have hcount (n : ℕ) : spatialLaw p starDim (A n) = ∑' c : SpatialCutPrefix, if P n c then c.weight p else 0 := by
    have ha : MeasurableSet (A n) := (measurableSet_endpoint _ _).inter (measurableSet_endpoint _ _)
    have he : ∀ᵐ ω ∂spatialLaw p starDim, (A n).indicator (fun _ ↦ (1:ℝ≥0∞)) ω =
        ∑' c : SpatialCutPrefix, c.kestenEvent.indicator (fun _ ↦ if P n c then (1:ℝ≥0∞) else 0) ω := by
      filter_upwards [Recurrence.spatial_spine_root_sides_finite_ae p starDim] with ω hf
      obtain ⟨c,⟨hd,hc⟩,hu⟩ := SpatialCutPrefix.existsUnique_kesten ω n (hf n)
      rw [tsum_eq_single c]
      · have hs := (vacantRecord_actual c n hd hc).2
        have ht : spatialSpine 0 ω (n+1)=c.arrivalSite := hd ▸ cut_arrival hc
        simp [A,P,hs,ht,hc,hd,Set.indicator_apply]
      · intro d hd'
        by_cases hm : ω ∈ d.kestenEvent
        · have hn : d.1.exitWord.length≠n+1 := fun h ↦ hd' (hu d ⟨h,hm⟩)
          simp [P,hm,hn]
        · simp [hm]
    rw [← lintegral_indicator_one ha]
    change (∫⁻ ω, (A n).indicator (fun _ ↦ (1:ℝ≥0∞)) ω ∂spatialLaw p starDim) = _
    rw [lintegral_congr_ae he,lintegral_tsum (fun c ↦
      (measurable_const.indicator c.measurableSet_kestenEvent).aemeasurable)]
    apply tsum_congr; intro c
    rw [lintegral_indicator c.measurableSet_kestenEvent,lintegral_const,Measure.restrict_apply_univ,c.kestenEvent_mass]
    split_ifs <;> simp
  have hj (n : ℕ) : srwMass n 0 x * srwMass 1 x y = spatialLaw p starDim (A n) := (spine_two_times p n 1 x y).symm
  rw [srwGreen,← ENNReal.tsum_mul_right]
  simp_rw [hj,hcount]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro c
  have hpos : 0 < c.1.exitWord.length := List.length_pos_iff.mpr c.1.exit_nonempty
  rw [tsum_eq_single (c.1.exitWord.length-1)]
  · have ht : P (c.1.exitWord.length-1) c ↔ c.departureSite=x ∧ c.arrivalSite=y := and_iff_right (by omega)
    simp only [ht]
  · intro n hn
    have hne : c.1.exitWord.length≠n+1 := by omega
    simp [P,hne]

/-- Marginal mass of all far-side prefixes facing one specified near cut.
The old root of the far side is at z, and the final step is the reverse bond. -/
theorem facing_cut_mass (p : CriticalOffspring) (z : Site starDim) (c : SpatialCutPrefix) :
    (∑' d : SpatialCutPrefix, if facingPrefixes z c d then d.weight p else 0) =
      srwGreen z c.arrivalSite * (2 * (starDim : ℝ≥0∞))⁻¹ := by
  let x := c.departureSite
  let y := c.arrivalSite
  have hf (d : SpatialCutPrefix) : facingPrefixes z c d ↔ d.departureSite=y-z ∧ d.arrivalSite=x-z := by
    simp only [facingPrefixes,position_with_origin z]
    change x=z+d.arrivalSite ∧ y=z+d.departureSite ↔ _
    have hs (s t : Site starDim) : s=z+t ↔ t=s-z := ⟨fun h ↦ by rw [h]; abel,fun h ↦ by rw [h]; abel⟩
    rw [hs,hs,and_comm]
  simp_rw [hf]
  rw [cut_bond_mass]
  have hg : srwGreen 0 (y-z) = srwGreen z y := by
    unfold srwGreen; apply tsum_congr; intro n; simp [srwMass_eq_srwHeat]
  rw [hg]
  congr 1
  have hadj : (lattice starDim).Adj y x := by
    have hh := position_child_adj 0 c.directions c.1.exitWord.dropLast (c.1.exitWord.getLast c.1.exit_nonempty)
    rw [List.dropLast_append_getLast] at hh
    exact hh.symm
  obtain ⟨s,hs⟩ : ∃ s : Dir starDim, y+dirVec s=x := by
    obtain ⟨i,h | h⟩ := hadj
    · exact ⟨(i,true),by simpa [dirVec_eq_unit] using h.symm⟩
    · exact ⟨(i,false),by simp [h,dirVec_eq_neg_unit]⟩
  have hset : {a : Dir starDim | y-z+dirVec a=x-z} = {s} := by
    ext a; change y-z+dirVec a=x-z ↔ a=s
    constructor
    · intro h; apply directionVector_injective
      calc
        dirVec a = (y-z+dirVec a)-(y-z) := by abel
        _ = (x-z)-(y-z) := by rw [h]
        _ = dirVec s := by rw [← hs]; abel
    · rintro rfl; rw [← hs]; abel
  calc
    srwMass 1 (y-z) (x-z) = srwStep (y-z) (x-z) := by simp [srwMass,ite_mul]
    _ = (2 * (starDim : ℝ≥0∞))⁻¹ := by rw [srwStep,hset,stepLaw_singleton]; norm_num

end BRW.Simplified

