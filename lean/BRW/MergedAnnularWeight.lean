module

public import BRW.SimplifiedSpineMoments
public import BRW.SimplifiedLocal
import all BRW.SimplifiedFiniteSpine
import all BRW.OrdinaryPoint

@[expose] public section

/-! Annular selection on the original infinite sample, §§4.4 and 5.3.
The normalized number of visits to the annulus weights the endpoint
experiment. Its second moments are bounded in every dimension at least
five. The two-time calculation extends Simplified.spineBoxVisits_square_mean. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Annular
open Simplified
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private green_real from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d]

def visits (Q : Finset (Site d)) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' n : ℕ, (Q : Set (Site d)).indicator 1 (spatialSpine 0 ω n)

omit [NeZero d] in
theorem measurable_at (n : ℕ) : Measurable (fun ω : SpatialSample d ↦ spatialSpine 0 ω n) :=
  measurable_to_countable' (fun z ↦ measurableSet_endpoint n z)

omit [NeZero d] in
theorem measurable_visits (Q : Finset (Site d)) : Measurable (visits Q) :=
  Measurable.tsum fun n ↦ (measurable_one.indicator Q.measurableSet).comp (measurable_at n)

/-- The two-time Green bound keeps the initial-site Green factor. It applies
to any finite set and includes the diagonal of the time sum. -/
theorem visits_square_mean (p : CriticalOffspring) (Q : Finset (Site d)) :
    (∫⁻ ω, visits Q ω ^ 2 ∂spatialLaw p d) ≤
      2 * ∑ x ∈ Q, ∑ y ∈ Q, srwGreen 0 x * srwGreen x y := by
  let I (n : ℕ) (ω : SpatialSample d) := (Q : Set (Site d)).indicator (1 : Site d → ℝ≥0∞) (spatialSpine 0 ω n)
  have hI (n) : Measurable (I n) := (measurable_one.indicator Q.measurableSet).comp (measurable_at n)
  let pair (n k : ℕ) (x y : Site d) := {ω : SpatialSample d | spatialSpine 0 ω n = x} ∩ {ω | spatialSpine 0 ω (n+k) = y}
  have hpair n k x y : MeasurableSet (pair n k x y) := (measurableSet_endpoint n x).inter (measurableSet_endpoint _ y)
  have hcount (n k : ℕ) (ω : SpatialSample d) : I n ω * I (n+k) ω =
      ∑ x ∈ Q, ∑ y ∈ Q, (pair n k x y).indicator (1 : SpatialSample d → ℝ≥0∞) ω := by
    simp [I,pair,Set.indicator_apply,ite_and, Finset.sum_ite_irrel,mul_ite]
    split_ifs <;> rfl
  have hint (n k : ℕ) : (∫⁻ ω, I n ω * I (n+k) ω ∂spatialLaw p d) =
      ∑ x ∈ Q, ∑ y ∈ Q, srwMass n 0 x * srwMass k x y := by
    simp_rw [hcount,lintegral_finsetSum _ (fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
      measurable_one.indicator (hpair n k x y)),
      lintegral_finsetSum _ (fun y _ ↦ measurable_one.indicator (hpair n k _ y)),
      lintegral_indicator_one (hpair n k _ _), pair, spine_two_times]
  calc
    _ ≤ ∫⁻ ω, 2 * ∑' n, ∑' k, I n ω * I (n+k) ω ∂spatialLaw p d :=
      lintegral_mono fun ω ↦ times_square_le (fun n ↦ I n ω)
    _ = 2 * ∑' n, ∑' k, ∑ x ∈ Q, ∑ y ∈ Q, srwMass n 0 x * srwMass k x y := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      congr 1
      rw [lintegral_tsum (f := fun n ω ↦ ∑' k, I n ω * I (n+k) ω)
        (fun n ↦ (Measurable.tsum fun k ↦ (hI n).mul (hI (n+k))).aemeasurable)]
      apply tsum_congr
      intro n
      rw [lintegral_tsum (f := fun k ω ↦ I n ω * I (n+k) ω) (fun k ↦ ((hI n).mul (hI (n+k))).aemeasurable)]
      exact tsum_congr (hint n)
    _ = _ := by
      simp only [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable), ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right, srwGreen]

theorem visits_square_finite (p : CriticalOffspring) (hd : 3 ≤ d) (Q : Finset (Site d)) :
    (∫⁻ ω, visits Q ω ^ 2 ∂spatialLaw p d) < ⊤ := by
  refine (visits_square_mean p Q).trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
  have hg (x y : Site d) : srwGreen x y < ⊤ := by
    rw [green_real hd]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.sum_lt_top.mpr fun _ _ ↦
    ENNReal.mul_lt_top (hg ..) (hg ..)

def weight (R : ℕ) (ω : SpatialSample d) :=
  (annulusGreen R (0 : Site d))⁻¹ * visits (spineAnnulus d R) ω

theorem measurable_weight (R : ℕ) : Measurable (weight (d := d) R) :=
  measurable_const.mul (measurable_visits _)

theorem bounded_square (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℕ, 0 < R →
      (∫⁻ ω, weight R ω ^ 2 ∂spatialLaw p d) ≤ C := by
  obtain ⟨D,hD,h⟩ := annulusDensity_bound hd
  refine ⟨2*D,ENNReal.mul_lt_top (by norm_num) hD.lt_top,fun R hR ↦ ?_⟩
  let Q := spineAnnulus d R
  let g := annulusGreen R (0 : Site d)
  obtain ⟨hp,hf⟩ := annulusGreen_pos_lt_top (by omega : 3 ≤ d) hR (0 : Site d)
  simp_rw [weight,mul_pow]
  rw [lintegral_const_mul _ ((measurable_visits _).pow_const _)]
  refine (mul_le_mul_right (visits_square_mean p Q) _).trans ?_
  calc
    _ = 2 * (g⁻¹ * ∑ x ∈ Q, srwGreen 0 x * (g⁻¹ * annulusGreen R x)) := by
      rw [pow_two,mul_left_comm _ 2]
      congr 1
      simp only [g,Q,annulusGreen,mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl
    _ ≤ 2 * (g⁻¹ * ∑ x ∈ Q, srwGreen 0 x * D) := mul_le_mul_right
      (mul_le_mul_right (sum_le_sum fun x _ ↦ mul_le_mul_right (h hR x) _) _) _
    _ = 2*D := by
      rw [← sum_mul]
      change 2 * (g⁻¹ * (g * D)) = _
      have hg : g⁻¹ * g = 1 := ENNReal.inv_mul_cancel hp.ne' hf.ne
      rw [← mul_assoc g⁻¹,hg,one_mul]

end BRW.Merged.Annular
