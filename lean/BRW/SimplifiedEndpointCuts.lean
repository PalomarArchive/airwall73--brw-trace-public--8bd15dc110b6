module

public import BRW.SimplifiedNamedPairing
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! The left side of the finite two-tree identity as an integral over the
original endpoint experiment. Depth n+1, cut index i and the readout of
both prefixes are evaluated on one common Kesten sample. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine

/-- Joint membership of the two forward cylinder records is measurable on the single original tree. -/
theorem measurableSet_jointCut (c d : SpatialCutPrefix) : MeasurableSet (jointCut c d) :=
  (c.measurable_continuation d.measurableSet_kestenEvent).inter c.measurableSet_kestenEvent

/-- Every cut index i and every remaining prefix depth k have exactly one joint cylinder on the same full-measure event. -/
theorem jointCut_partition (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p starDim, ∀ i k : ℕ, ∃! t : SpatialCutPrefix × SpatialCutPrefix,
      t.1.1.exitWord.length=i+1 ∧ t.2.1.exitWord.length=k+1 ∧ ω∈jointCut t.1 t.2 := by
  let μ := spatialLaw p starDim
  have far (c : SpatialCutPrefix) : ∀ᵐ ω ∂μ, ω∈c.kestenEvent → ∀ k, ∃! f : SpatialCutPrefix,
      f.1.exitWord.length=k+1 ∧ c.continuation ω∈f.kestenEvent := by
    let A (X : SpatialSample starDim) := ∀ k : ℕ, ∃! f : SpatialCutPrefix, f.1.exitWord.length=k+1 ∧ X∈f.kestenEvent
    have hA : ∀ᵐ X ∂μ, A X := (Recurrence.spatial_spine_root_sides_finite_ae p starDim).mono fun X h k ↦
      SpatialCutPrefix.existsUnique_kesten X k (h k)
    have hq : Measure.QuasiMeasurePreserving c.continuation (μ.restrict c.kestenEvent) μ :=
      ⟨c.measurable_continuation,by rw [c.kestenEvent_continuation]; exact Measure.smul_absolutelyContinuous⟩
    exact (ae_restrict_iff' c.measurableSet_kestenEvent).mp (hq.ae hA)
  filter_upwards [Recurrence.spatial_spine_root_sides_finite_ae p starDim,ae_all_iff.mpr far] with ω hω hfar i k
  obtain ⟨c,hc,huc⟩ := SpatialCutPrefix.existsUnique_kesten ω i (hω i)
  obtain ⟨f,hf,huf⟩ := hfar c hc.2 k
  refine ⟨(c,f),⟨hc.1,hf.1,hf.2,hc.2⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hba,haa⟩
  obtain rfl := huc a ⟨ha,haa⟩
  exact Prod.ext rfl (huf _ ⟨hb,hba⟩)

/-- Integral over the original endpoint law and every edge along its actual finite spine. The joint prefix record retains the entire forward continuation up to the vacancy. -/
def endpointPairIntegral (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → SpatialCutPrefix → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ ω in {ω : SpatialSample starDim | spatialSpine 0 ω (n+1)=z},
    ∑' q : SpatialCutPrefix × SpatialCutPrefix, if q.1.1.exitWord.length+(q.2.1.exitWord.length-1)=n+1 then
      (jointCut q.1 q.2).indicator (fun _ ↦ F q.1 (reversePrefix q.2 (facingStep q.1))) ω else 0 ∂spatialLaw p starDim

/-- The joint-cut sum is the restricted integral over endpoint times in the definition of μ_z. The selected edge is counted once at its cut index. -/
theorem twoSidedCutMass_endpoint (p : CriticalOffspring) (z : Site starDim) (F : SpatialCutPrefix → SpatialCutPrefix → ℝ≥0∞) :
    twoSidedCutMass p z F = endpointPairIntegral p z F := by
  let μ := spatialLaw p starDim
  let time (q : SpatialCutPrefix × SpatialCutPrefix) := q.1.1.exitWord.length+(q.2.1.exitWord.length-1)
  let G (q : SpatialCutPrefix × SpatialCutPrefix) := F q.1 (reversePrefix q.2 (facingStep q.1))
  let E (n : ℕ) := {ω : SpatialSample starDim | spatialSpine 0 ω (n+1)=z}
  let mass (n : ℕ) (q : SpatialCutPrefix × SpatialCutPrefix) := if time q=n+1 then
      μ (jointCut q.1 q.2 ∩ E n) * G q else 0
  have hright : endpointPairIntegral p z F = ∑' n, ∑' q, mass n q := by
    apply tsum_congr; intro n
    have hm q : Measurable (fun ω : SpatialSample starDim ↦ if time q=n+1 then (jointCut q.1 q.2).indicator (fun _ ↦ G q) ω else 0) := by
      by_cases h : time q=n+1 <;> simp only [h,ite_true,ite_false]
      · exact measurable_const.indicator (measurableSet_jointCut ..)
      · exact measurable_const
    rw [lintegral_tsum (fun q ↦ (hm q).aemeasurable)]
    apply tsum_congr; intro q
    by_cases h : time q=n+1
    · simp only [h,ite_true,mass,lintegral_indicator (measurableSet_jointCut ..),lintegral_const,Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_jointCut ..)]
      exact mul_comm ..
    · simp [mass,h]
  rw [hright,ENNReal.tsum_comm]
  let val (q : SpatialCutPrefix × SpatialCutPrefix) := μ (jointCut q.1 q.2) *
    (if position q.1.arrivalSite q.2.directions q.2.1.exitWord.dropLast=z then G q else 0)
  change (∑' c, ∑' f, val (c,f)) = _
  rw [← ENNReal.tsum_prod' (f := val)]
  apply tsum_congr; intro q
  have hpos : 0 < time q := Nat.add_pos_left (List.length_pos_iff.mpr q.1.1.exit_nonempty) _
  let n := time q-1
  have hn : time q=n+1 := by dsimp [n]; omega
  rw [tsum_eq_single n (fun j hj ↦ ite_eq_right (show time q≠j+1 by omega))]
  simp only [ite_eq_left hn]
  dsimp only [val]
  by_cases hz : position q.1.arrivalSite q.2.directions q.2.1.exitWord.dropLast=z
  · have he : jointCut q.1 q.2 ∩ E n=jointCut q.1 q.2 := Set.inter_eq_left.mpr fun ω hw ↦ by
      change spatialSpine 0 ω (n+1)=z
      rw [← hn]; exact (jointCut_endpoint hw).trans hz
    rw [he,ite_eq_left hz]
  · have he : jointCut q.1 q.2 ∩ E n=∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hw ↦ hz (by
      have ha := jointCut_endpoint hw.1
      have hb : spatialSpine 0 ω (n+1)=z := hw.2
      rw [← hn] at hb; exact ha.symm.trans hb)
    simp [he,hz,μ]

end BRW.Simplified
