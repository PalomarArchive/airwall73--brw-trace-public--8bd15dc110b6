module

public import BRW.MergedJoinHit
public import BRW.MergedTerminalTips
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! In the two-tree experiment the weighted crossing sum with reciprocal
cut conductance is precisely the indicator of an available join in the
radius window. Empty boundaries contribute zero. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified
open BRW.Cut (reaches)
open private measurableSet_reaches measurable_cutConductance_code from BRW.ProofOutsideEstimate

attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

def charge (s t : ℝ) (u : TestInput) : ℝ≥0∞ :=
  if kept u.observations s t u.rootSide then inverseBoundary u else 0

theorem measurable_beyond {s : ℝ} (hs : 0 ≤ s) :
    MeasurableSet {z : TestCode | cutBeyond s (decodeTest z)} := by
  simp only [beyond_iff hs,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun q ↦ (MeasurableSet.const _).inter (measurableSet_reaches q)

theorem measurable_charge {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : measurableTest (charge s t) :=
  Measurable.ite ((measurable_beyond hs).inter (measurable_beyond ht).compl)
    measurable_cutConductance_code.inv measurable_const

def joins (D : Observations 5) (A : Set Name) := (crossing D A).Nonempty

theorem weighted_join (D : Observations 5) (A : Set Name) (s t : ℝ)
    (hf : D.pairs.Finite) (hp : ∀ e ∈ D.pairs, 0 < D.conductance e) :
    (∑' e, if e ∈ crossing D A then (D.conductance e : ℝ≥0∞) * charge s t ⟨D,A,e⟩ else 0) =
      if kept D s t A ∧ joins D A then 1 else 0 := by
  have he : (∑' e, if e ∈ crossing D A then
      (D.conductance e : ℝ≥0∞) * charge s t ⟨D,A,e⟩ else 0) = crossingSum (charge s t) D A := by
    rw [crossingSum,tsum_subtype (crossing D A)
      (fun e ↦ (D.conductance e : ℝ≥0∞) * charge s t ⟨D,A,e⟩)]
    simp [Set.indicator_apply]
  rw [he]
  by_cases hw : kept D s t A
  · simp only [crossingSum,charge,hw,ite_true,true_and,inverseBoundary,ENNReal.tsum_mul_right]
    change cutConductance D A * (cutConductance D A)⁻¹ = _
    by_cases hj : joins D A
    · rw [ite_eq_left hj]
      apply ENNReal.mul_inv_cancel
      · obtain ⟨e,he⟩ := hj
        intro h
        have hz := ENNReal.tsum_eq_zero.mp h ⟨e,he⟩
        exact (Nat.cast_ne_zero.mpr (hp e he.1).ne') hz
      · have ha : (crossing D A).Finite := hf.subset fun _ h ↦ h.1
        let _ := ha.fintype
        rw [cutConductance,tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.natCast_ne_top _
    · have he : cutConductance D A = 0 :=
        ENNReal.tsum_eq_zero.mpr fun e ↦ (hj ⟨e.val,e.property⟩).elim
      simp [he,hj]
  · simp [crossingSum,charge,hw]

theorem charge_forest_le (z : Site 5) (T U : Ord.Sample 5) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    forestBoundaryMean z (T,U) (charge s t) ≤
    if ENNReal.ofReal s < Ord.radius T ∧ Ord.radius T ≤ ENNReal.ofReal t ∧
        meets z (Ord.radius T) U then 1 else 0 := by
  by_cases hex : ∃ i : SpatialCutPrefix × SpatialCutPrefix,
      (T,U) ∈ i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent
  · let i := hex.choose
    have hi : (T,U) ∈ i.1.ordinaryEvent ×ˢ i.2.ordinaryEvent := hex.choose_spec
    rw [forestBoundaryMean_on hi]
    let g := poolGeometry z i
    let μ := treeRandomization g.1 g.2 (geometry_finite g)
    let B : ℝ≥0∞ := if ENNReal.ofReal s < Ord.radius T ∧ Ord.radius T ≤ ENNReal.ofReal t ∧
        meets z (Ord.radius T) U then 1 else 0
    change (∫⁻ X : GeometryDraw g, _ ∂μ) ≤ B
    rw [← show (∫⁻ _X : GeometryDraw g, B ∂μ) = B by simp [μ]]
    apply lintegral_mono_ae
    filter_upwards [treeRandomization_good _ _ (geometry_finite g)] with X hX
    let D := pooledObservation (z := z) (c := i.1) (f := i.2) X
    let A := firstSide (z := z) (c := i.1) (f := i.2) X
    obtain ⟨hf,hp⟩ := pooled_finite_pos (z := z) (c := i.1) (f := i.2) X
    change (∑' e, if e ∈ crossing D A then (D.conductance e : ℝ≥0∞) *
      charge s t ⟨D,A,e⟩ else 0) ≤ B
    rw [weighted_join D A s t hf hp]
    split
    · rename_i h
      have h₁ := (pooled_beyond (z := z) (f := i.2) hi.1 (X := X) hX.1 hs).mp h.1.1
      have h₂ := (pooled_beyond (z := z) (f := i.2) hi.1 (X := X) hX.1 ht).not.mp h.1.2
      have h₃ := join_hit (z := z) hi.1 hi.2 (X := X) hX.1 h.2
      exact (ite_eq_left (show ENNReal.ofReal s < Ord.radius T ∧
        Ord.radius T ≤ ENNReal.ofReal t ∧ meets z (Ord.radius T) U from
        ⟨h₁,le_of_not_gt h₂,h₃⟩)).symm.le
    · exact bot_le
  · rw [forestBoundaryMean,dite_eq_right hex]
    exact bot_le

end BRW.Merged.Star
