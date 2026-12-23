module

public import BRW.SimplifiedConditionalFlow
public import BRW.SimplifiedFiniteSpine
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import all BRW.ProofTelescopeEstimate
import all BRW.SimplifiedFiniteSpine
import all BRW.OrdinaryPoint

@[expose] public section

/-! The second moment of spinal visits and the finite-core contribution to
the mean energy of the conditional displaced flow in §5.3. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open private measurable_spatialSpine from BRW.ProofTelescopeEstimate
open private endpoint_mass measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private green_real from BRW.OrdinaryPoint

/-- The joint law of two ordered positions of the spatial spine. -/
theorem spine_two_times {d : ℕ} [NeZero d] (p : CriticalOffspring) (n k : ℕ) (x y : Site d) :
    spatialLaw p d ({ω | spatialSpine 0 ω n = x} ∩ {ω | spatialSpine 0 ω (n+k) = y}) =
      srwMass n 0 x * srwMass k x y := by
  simpa only [Set.mem_univ, true_and, endpoint_mass] using
    prefix_endpoint_mass p n k Set.univ MeasurableSet.univ x y

/-- Ordering two time indices bounds the square of a nonnegative occupation
sum by twice its ordered-pair sum, with the diagonal counted on both sides. -/
theorem times_square_le (a : ℕ → ℝ≥0∞) :
    (∑' n, a n)^2 ≤ 2 * ∑' n, ∑' k, a n * a (n+k) := by
  let f (q : ℕ × ℕ) := a q.1 * a q.2
  let g : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ × ℕ :=
    Sum.elim (fun q ↦ (q.1,q.1+q.2)) (fun q ↦ (q.1+q.2,q.1))
  have hg : Function.Surjective g := by
    rintro ⟨i,j⟩
    rcases le_total i j with h | h
    · exact ⟨.inl (i,j-i), Prod.ext rfl (by dsimp [g]; omega)⟩
    · exact ⟨.inr (j,i-j), Prod.ext (by dsimp [g]; omega) rfl⟩
  calc
    _ = ∑' q, f q := by rw [ENNReal.tsum_prod']; simp only [f, pow_two, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ ∑' q, f (g q) := ENNReal.tsum_le_tsum_comp_of_surjective hg _
    _ = _ := by
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      simp only [g,f,Sum.elim_inl,Sum.elim_inr,ENNReal.tsum_prod',two_mul]
      congr 1
      exact tsum_congr fun n ↦ tsum_congr fun k ↦ mul_comm _ _

/-- The two-time Green bound keeps the initial-site Green factor. It applies
to any finite set and includes the diagonal of the time sum. -/
theorem spineBoxVisits_square_mean (p : CriticalOffspring) (Q : Finset (Site 5)) :
    (∫⁻ ω, spineBoxVisits Q ω ^ 2 ∂spatialLaw p 5) ≤
      2 * ∑ x ∈ Q, ∑ y ∈ Q, srwGreen 0 x * srwGreen x y := by
  let I (n : ℕ) (ω : SpatialSample 5) := (Q : Set (Site 5)).indicator (1 : Site 5 → ℝ≥0∞) (spatialSpine 0 ω n)
  have hI (n) : Measurable (I n) := (measurable_one.indicator Q.measurableSet).comp (measurable_spatialSpine n)
  let pair (n k : ℕ) (x y : Site 5) := {ω : SpatialSample 5 | spatialSpine 0 ω n = x} ∩ {ω | spatialSpine 0 ω (n+k) = y}
  have hpair n k x y : MeasurableSet (pair n k x y) := (measurableSet_endpoint n x).inter (measurableSet_endpoint _ y)
  have hcount (n k : ℕ) (ω : SpatialSample 5) : I n ω * I (n+k) ω =
      ∑ x ∈ Q, ∑ y ∈ Q, (pair n k x y).indicator (1 : SpatialSample 5 → ℝ≥0∞) ω := by
    simp [I,pair,Set.indicator_apply,ite_and, Finset.sum_ite_irrel,mul_ite]
    split_ifs <;> rfl
  have hint (n k : ℕ) : (∫⁻ ω, I n ω * I (n+k) ω ∂spatialLaw p 5) =
      ∑ x ∈ Q, ∑ y ∈ Q, srwMass n 0 x * srwMass k x y := by
    simp_rw [hcount,lintegral_finsetSum _ (fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
      measurable_one.indicator (hpair n k x y)),
      lintegral_finsetSum _ (fun y _ ↦ measurable_one.indicator (hpair n k _ y)),
      lintegral_indicator_one (hpair n k _ _), pair, spine_two_times]
  calc
    _ ≤ ∫⁻ ω, 2 * ∑' n, ∑' k, I n ω * I (n+k) ω ∂spatialLaw p 5 :=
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

/-- Each coordinate of the actual sampled and conditional currents is square integrable. -/
theorem conditionalSpineFlow_memLp_two (p : CriticalOffspring) (x : Site 5) (i : Fin 5) :
    MemLp (fun t ↦ conditionalSpineFlow p t x i) 2 (shiftExperiment p) := by
  let Q := latticeCube (0 : Site 5) (2*(1+dist 0 x)+1)
  have hgreen (a b : Site 5) : srwGreen a b < ⊤ := (green_real (by decide : 3 ≤ 5) a b) ▸ ENNReal.ofReal_lt_top
  have hz : ∀ᵐ t ∂shiftExperiment p, ∀ j, t.2 j ∈ Set.Ico 0 1 := Measure.quasiMeasurePreserving_snd.ae shiftLaw_mem_cube
  have hsq : (∫⁻ t, ‖sampledCrossings t x i‖ₑ ^ 2 ∂shiftExperiment p) < ⊤ := by
    apply (lintegral_mono_ae (hz.mono (fun t ht ↦ pow_le_pow_left' (enorm_displacedSpineFlow_le t.1.1 (shiftObservation t) ht x i) 2))).trans_lt
    change (∫⁻ t, (spineBoxVisits Q t.1.1)^2 ∂shiftExperiment p) < ⊤
    rw [(shiftExperiment_tree p).lintegral_comp ((measurable_spineBoxVisits Q).pow_const 2)]
    apply (spineBoxVisits_square_mean p Q).trans_lt
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.sum_lt_top.mpr fun b _ ↦ ENNReal.mul_lt_top (hgreen _ _) (hgreen _ _))
  have hL : MemLp (fun t ↦ sampledCrossings t x i) 2 (shiftExperiment p) := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (measurable_sampledCrossings x i).aestronglyMeasurable).mpr
    simpa using hsq
  exact hL.condExp (by norm_num)

/-- Every finite collection of positive bonds has finite mean energy under
the actual conditional current. In particular this handles the central box. -/
theorem conditionalSpineFlow_core_energy (p : CriticalOffspring) (Q : Finset (Site 5)) :
    (∫⁻ t, ∑ i : Fin 5, ∑ x ∈ Q, ENNReal.ofReal (conditionalSpineFlow p t x i ^ 2) ∂shiftExperiment p) < ⊤ := by
  have hcoord (i : Fin 5) (x : Site 5) : Measurable (fun t ↦ ENNReal.ofReal (conditionalSpineFlow p t x i ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable).pow_const 2)
  rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ (fun x _ ↦ hcoord i x))]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  rw [lintegral_finsetSum _ (fun x _ ↦ hcoord i x)]
  apply ENNReal.sum_lt_top.mpr
  intro x _
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) (conditionalSpineFlow_memLp_two p x i)
  simpa [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using h

end BRW.Simplified
