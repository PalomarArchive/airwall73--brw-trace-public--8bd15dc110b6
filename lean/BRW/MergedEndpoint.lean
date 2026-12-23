module

public import BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! The counting definition of μ_z in §3.2 on the same marked records
as the local convergence theorem. In particular, the integrand may be
unbounded and the endpoint may have been visited many times. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Merged
open Simplified
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine

variable {d : ℕ} [NeZero d]

theorem endpoint_count (p : CriticalOffspring) (z : Site d)
    {F : SpineRecord d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F r ∂endpointMeasure p z) = ∫⁻ ω, ∑' n : ℕ,
      {w : SpatialSample d | spatialSpine 0 w (n+1) = z}.indicator
        (fun w ↦ F (truncateSpine (n+1) w)) ω ∂spatialLaw p d := by
  rw [endpointMeasure,lintegral_sum_measure,lintegral_tsum (f := fun n : ℕ ↦
    {w : SpatialSample d | spatialSpine 0 w (n+1) = z}.indicator
      (fun w ↦ F (truncateSpine (n+1) w))) (fun n ↦
    ((hF.comp (measurable_truncateSpine (n+1))).indicator (measurableSet_endpoint (n+1) z)).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_map hF (measurable_truncateSpine _),lintegral_indicator (measurableSet_endpoint _ z)]

theorem endpoint_finite (p : CriticalOffspring) (z : Site d) :
    ∀ᵐ r ∂endpointMeasure p z, {w | r.particles w ≠ .inl ()}.Finite := by
  apply Measure.ae_sum_iff.mpr
  intro n
  have hm : MeasurableSet {r : SpineRecord d | {w | r.particles w ≠ .inl ()}.Finite} := by
    let E (N : ℕ) := {r : SpineRecord d | ∀ w, N < Encodable.encode w → r.particles w = .inl ()}
    have he : {r : SpineRecord d | {w | r.particles w ≠ .inl ()}.Finite} = ⋃ N, E N := by
      ext r
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨N,hN⟩ := (h.image Encodable.encode).bddAbove
        exact ⟨N,fun w hw ↦ Classical.byContradiction fun hh ↦ hw.not_ge (hN ⟨w,hh,rfl⟩)⟩
      · rintro ⟨N,hN⟩
        apply ((Set.finite_Iic N).preimage Encodable.encode_injective.injOn).subset
        exact fun w hw ↦ le_of_not_gt fun h ↦ hw (hN w h)
    rw [he]
    refine MeasurableSet.iUnion fun N ↦ ?_
    simp only [E,Set.setOf_forall]
    refine MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hp : Measurable (fun r : SpineRecord d ↦ r.particles w) :=
      (measurable_pi_apply w).comp (measurable_snd.comp
        (comap_measurable (fun r : SpineRecord d ↦ (Encodable.encode r.emptySlot,r.particles))))
    apply hp (t := {Sum.inl ()})
    exact measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet,
      (Set.to_countable _).measurableSet⟩
  apply (ae_map_iff (measurable_truncateSpine _).aemeasurable hm).mpr
  exact ae_restrict_of_ae ((truncateSpine_finite_ae p).mono fun _ h ↦ h _)

end BRW.Merged
