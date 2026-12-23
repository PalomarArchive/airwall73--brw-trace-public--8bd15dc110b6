module

public import BRW.SimplifiedVisitMoments
import all BRW.ProofTelescopeEstimate
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! Dec23 (6.10), retaining the first visit factor. The time indices
after the first one may coincide with one another or with the first. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified
open private measurable_spatialSpine from BRW.ProofTelescopeEstimate
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine

theorem visits_first_factor (p : CriticalOffspring) (Q : Finset (Site 5)) (D : ℝ≥0∞)
    (hD : ∀ x : Site 5, ∑ y ∈ Q, srwGreen x y ≤ D) (k : ℕ) :
    (∫⁻ ω, spineBoxVisits Q ω^(k+1) ∂spatialLaw p 5) ≤
      (k+1).factorial * D^k * ∫⁻ ω, spineBoxVisits Q ω ∂spatialLaw p 5 := by
  let μ := spatialLaw p 5
  let H (n : ℕ) (y : Site 5) := {ω : SpatialSample 5 | spatialSpine 0 ω n = y}
  let I (n : ℕ) (ω : SpatialSample 5) :=
    (Q : Set (Site 5)).indicator (1 : Site 5 → ℝ≥0∞) (spatialSpine 0 ω n)
  have hI (n) : Measurable (I n) :=
    (measurable_one.indicator Q.measurableSet).comp (measurable_spatialSpine n)
  let V := spineVisitTail Q
  let B : ℝ≥0∞ := k.factorial * D^k
  have hterm (n) : (∫⁻ ω, I n ω * (V n ω)^k ∂μ) ≤ B * ∫⁻ ω, I n ω ∂μ := by
    have he (ω) : I n ω * (V n ω)^k =
        ∑ y ∈ Q, (H n y).indicator (fun q ↦ (V n q)^k) ω := by
      by_cases h : spatialSpine 0 ω n ∈ Q <;> simp [I,H,Set.indicator_apply,h,eq_comm]
    have he' (ω) : I n ω = ∑ y ∈ Q, (H n y).indicator (1 : SpatialSample 5 → ℝ≥0∞) ω := by
      by_cases h : spatialSpine 0 ω n ∈ Q <;> simp [I,H,Set.indicator_apply,h,eq_comm]
    rw [lintegral_congr he,lintegral_finsetSum _
      (fun y _ ↦ ((measurable_spineVisitTail Q n).pow_const k).indicator (measurableSet_endpoint n y)),
      lintegral_congr he',lintegral_finsetSum _
      (fun y _ ↦ measurable_one.indicator (measurableSet_endpoint n y)),mul_sum]
    apply sum_le_sum
    intro y _
    have hm : MeasurableSet (H n y) := measurableSet_endpoint n y
    rw [lintegral_indicator hm,lintegral_indicator_one hm]
    simpa only [Set.mem_univ,true_and] using
      spineVisitTail_moment p Q D hD k n Set.univ MeasurableSet.univ y
  calc
    _ ≤ ∫⁻ ω, (k+1 : ℕ) * ∑' n, I n ω * V n ω^k ∂μ :=
      lintegral_mono fun ω ↦ occupation_power_le (fun n ↦ I n ω) k
    _ = (k+1 : ℕ) * ∑' n, ∫⁻ ω, I n ω * V n ω^k ∂μ := by
      rw [lintegral_const_mul' _ _ (by simp),lintegral_tsum (f := fun n ω ↦ I n ω * V n ω^k)
        (fun n ↦ ((hI n).mul ((measurable_spineVisitTail Q n).pow_const k)).aemeasurable)]
    _ ≤ (k+1 : ℕ) * ∑' n, B * ∫⁻ ω, I n ω ∂μ := mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _
    _ = _ := by
      rw [ENNReal.tsum_mul_left,← lintegral_tsum (f := I) (fun n ↦ (hI n).aemeasurable)]
      simp only [B,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
      rfl

theorem walk_moments : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (z : Site 5)
    (m : ℝ), 1 ≤ m → ∀ k : ℕ, 1 ≤ k →
    let V := spineBoxVisits (latticeCube z (15*m))
    (∫⁻ ω, V ω^k ∂spatialLaw p 5) ≤ k.factorial * (ENNReal.ofReal (C*m^2))^(k-1) *
      ∫⁻ ω, V ω ∂spatialLaw p 5 := by
  obtain ⟨B,hB,h⟩ := cube_spine_green_bound
  refine ⟨B*15^2, by positivity,fun p z m hm k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    apply visits_first_factor
    intro x
    rw [show B*15^2*m^2 = B*(15*m)^2 by ring]
    exact h z x _ (by linarith)

end BRW.Merged
