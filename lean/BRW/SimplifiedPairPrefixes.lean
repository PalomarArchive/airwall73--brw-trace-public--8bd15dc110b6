module

public import BRW.SimplifiedFiniteSpine
public import BRW.ProofCuttingIdentity
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! The two measures in the §3.2 finite counting argument, evaluated on
actual marked plane-prefix cylinders. The extra step direction in a prefix
is retained in the count and forgotten by the vacant-slot record. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut Recurrence
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open BRW.Cut.SpatialCutPrefix (exitParent_mem)

/-- The plane prefix with its outgoing slot vacant, forgetting the unused direction into that slot. -/
def vacantRecord (c : SpatialCutPrefix) : SpineRecord starDim where
  emptySlot := c.1.exitWord
  particles w := if w ∈ c.1.parents then .inr (position 0 c.directions w) else .inl ()

/-- The coded finite prefix reads the actual truncation, including the empty ordered slot and its owner's site. -/
theorem vacantRecord_actual {ω : SpatialSample starDim} (c : SpatialCutPrefix) (n : ℕ)
    (hd : c.1.exitWord.length = n+1) (h : ω ∈ c.kestenEvent) :
    truncateSpine n ω = vacantRecord c ∧ spatialSpine 0 ω n = c.departureSite := by
  have he : spine ω.1 (n+1) = c.1.exitWord := hd ▸ h.1.1
  have hp : spine ω.1 n = c.1.exitWord.dropLast := by rw [← he,spine,List.dropLast_concat]
  constructor
  · have hfield : (truncateSpine n ω).particles = (vacantRecord c).particles := by
      funext w
      by_cases hw : w ∈ c.1.parents
      · have hreal := (c.1.rootSide_exact h.1 w).mp hw
        simp [truncateSpine,vacantRecord,he,hw,hreal,c.position_rootSide h w ((c.1.rootSide w).mp hw).1]
      · have hnot := mt (c.1.rootSide_exact h.1 w).mpr hw
        simp [truncateSpine,vacantRecord,he,hw,hnot]
    exact congrArg₂ SpineRecord.mk he hfield
  · change position 0 ω.2 (spine ω.1 n) = _
    rw [hp]
    exact c.position_rootSide h _ ((c.1.rootSide _).mp (exitParent_mem c)).1

/-- Integration against the actual endpoint measure is a countable sum of its finite prefix weights.
Each cutoff in depth uses the full-measure partition according to the original finite genealogy. -/
theorem endpointMeasure_prefix_sum (p : CriticalOffspring) (z : Site starDim) (F : SpineRecord starDim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F X ∂endpointMeasure p z) = ∑' n : ℕ, ∑' c : SpatialCutPrefix,
      if c.1.exitWord.length = n+2 ∧ c.departureSite = z then c.weight p * F (vacantRecord c) else 0 := by
  rw [endpointMeasure,lintegral_sum_measure]
  apply tsum_congr; intro n
  let μ := spatialLaw p starDim
  let H := {ω : SpatialSample starDim | spatialSpine 0 ω (n+1) = z}
  let G (c : SpatialCutPrefix) := if c.1.exitWord.length = n+2 ∧ c.departureSite = z then F (vacantRecord c) else 0
  rw [lintegral_map hF (measurable_truncateSpine _),← lintegral_indicator (measurableSet_endpoint _ _)]
  have ht : ∀ᵐ ω ∂μ, H.indicator (fun t ↦ F (truncateSpine (n+1) t)) ω =
      ∑' c : SpatialCutPrefix, c.kestenEvent.indicator (fun _ ↦ G c) ω := by
    filter_upwards [Recurrence.spatial_spine_root_sides_finite_ae p starDim] with ω hf
    obtain ⟨c,⟨hd,hc⟩,hu⟩ := SpatialCutPrefix.existsUnique_kesten ω (n+1) (hf (n+1))
    obtain ⟨hp,he⟩ := vacantRecord_actual c (n+1) hd hc
    rw [tsum_eq_single c]
    · by_cases hz : c.departureSite = z <;> simp [H,G,he,hz,hp,hd,hc]
    · intro a ha
      by_cases hm : ω ∈ a.kestenEvent
      · have hn : a.1.exitWord.length ≠ n+2 := fun h ↦ ha (hu a ⟨h,hm⟩)
        simp [G,hm,hn]
      · simp [hm]
  rw [lintegral_congr_ae ht,lintegral_tsum (fun c ↦
    (measurable_const.indicator c.measurableSet_kestenEvent).aemeasurable)]
  apply tsum_congr; intro c
  rw [lintegral_indicator c.measurableSet_kestenEvent,lintegral_const,Measure.restrict_apply_univ,c.kestenEvent_mass]
  dsimp only [G]; split_ifs <;> simp [mul_comm]

/-- Facing leaves have opposite traversals of the same physical bond, with the second ordinary root at z. -/
def facingPrefixes (z : Site starDim) (c d : SpatialCutPrefix) : Prop :=
  c.departureSite = position z d.directions d.1.exitWord ∧
    c.arrivalSite = position z d.directions d.1.exitWord.dropLast

/-- The two-independent-ordinary-tree side of the finite pairing in dimensions at least five,
with a specified leaf on each side. Summing over all addresses counts multiplicities
at repeated sites; the two sterile leaves supply precisely the factor p₀ squared. -/
theorem ordinary_facing_pair_sum (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → SpatialCutPrefix → ℝ≥0∞) :
    (∫⁻ T, ∑' i : SpatialCutPrefix × SpatialCutPrefix,
      (i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent).indicator (fun _ ↦ if facingPrefixes z i.1 i.2 then F i.1 i.2 else 0) T
      ∂(Ord.law p starDim).prod (Ord.law p starDim)) =
      (p.μ 0)^2 * ∑' i : SpatialCutPrefix × SpatialCutPrefix,
        if facingPrefixes z i.1 i.2 then i.1.weight p * i.2.weight p * F i.1 i.2 else 0 := by
  rw [lintegral_tsum fun i ↦ (measurable_const.indicator
    (i.1.measurableSet_ordinaryEvent.prod i.2.measurableSet_ordinaryEvent)).aemeasurable,← ENNReal.tsum_mul_left]
  apply tsum_congr; intro i
  rw [lintegral_indicator (i.1.measurableSet_ordinaryEvent.prod i.2.measurableSet_ordinaryEvent),
    lintegral_const,Measure.restrict_apply_univ,Measure.prod_prod]
  change _ * (ordinarySpatialLaw p i.1.ordinaryEvent * ordinarySpatialLaw p i.2.ordinaryEvent) = _
  rw [i.1.ordinaryEvent_mass,i.2.ordinaryEvent_mass]
  split_ifs <;> simp [pow_two]
  ac_rfl

end BRW.Simplified
