module

public import BRW.SimplifiedShiftProjection
public import BRW.SimplifiedSpineMoments
import all BRW.ProofTelescopeEstimate
import all BRW.ObservedGeometryFive

@[expose] public section

/-! The visit estimate of §5.3 for the actual shared shift. This uses the
bounded probability of a routed crossing before conditioning on the network. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private spine_adj from BRW.ProofTelescopeEstimate
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- Uniform single-step majorant, including the localizing indicator at the
unshifted start, for integration over the one common vector. -/
theorem meanStep_visit_le (D : Observations 5) (a v z : Site 5) (i : Fin 5) (ha : dist a v ≤ 1)
    (r : ℝ) (hr : 5*shiftScale D z ≤ r) :
    ‖∫ Z, displacedStep D Z a v z i ∂shiftLaw‖ₑ ≤ ENNReal.ofReal (5^5*(32/shiftScale D z)^5) *
      (latticeCube z r : Set (Site 5)).indicator 1 a := by
  let b := s(a,v)
  have he := Sym2.eq_iff.mp (bondEnds_mk b)
  have hd : dist (bondEnds b).1 (bondEnds b).2 ≤ 1 := by
    rcases he with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr]
    · exact ha
    · rwa [dist_comm]
  simp_rw [displacedStep_eq_signed_route D _ a v z i,integral_const_mul]
  change ‖stepSign b a v * meanRoutedCrossing D b z i‖ₑ ≤ _
  by_cases h : meanRoutedCrossing D b z i = 0
  · simp [h]
  obtain ⟨Z,hZ,hc⟩ := exists_shift_of_mean_ne_zero D h
  have hs := (routed_scales D hZ hd hc).2
  have hp : 0 < shiftScale D z := by unfold shiftScale; positivity
  have hx : a ∈ latticeCube z r := by
    apply (mem_latticeCube_iff_dist_le _ _ (by linarith)).mpr
    rcases he with he | he
    · rw [← he.1]; linarith [hs.1]
    · rw [← he.2]; exact hs.2.trans hr
  rw [Set.indicator_of_mem hx,Pi.one_apply,mul_one,enorm_mul]
  have hf : ‖stepSign b a v‖ₑ ≤ 1 := by unfold stepSign bondFlag; split_ifs <;> norm_num
  calc
    _ ≤ 1 * routeUse D b z i := mul_le_mul hf (meanRoutedCrossing_le_use D b z i) zero_le zero_le
    _ ≤ _ := (one_mul _).le.trans (routeUse_le_scale D b z i hd)

/-- First average of all spine crossings, with the inverse fifth power of
the observed scale and the actual number of spine visits to the local cube. -/
theorem shiftAverage_visit_le (ω : SpatialSample 5) (hω : ∀ v : Site 5,
    {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (D : Observations 5) (z : Site 5) (i : Fin 5) (r : ℝ) (hr : 5*shiftScale D z ≤ r) :
    ‖∫ Z, displacedSpineFlow ω D Z z i ∂shiftLaw‖ₑ ≤
      ENNReal.ofReal (5^5*(32/shiftScale D z)^5) * spineBoxVisits (latticeCube z r) ω := by
  let Y := spatialSpine 0 ω
  let N := (spineTimes_finite ω hω (routeInputBox z)).toFinset
  let f (n : ℕ) (Z : Fin 5 → ℝ) := displacedStep D Z (Y n) (Y (n+1)) z i
  have hd (n : ℕ) := dist_le_one_of_lattice_adj (spine_adj ω n)
  have htr : (fun Z ↦ displacedSpineFlow ω D Z z i) =ᵐ[shiftLaw] (fun Z ↦ ∑ n ∈ N, f n Z) := by
    filter_upwards [shiftLaw_mem_cube] with Z hZ
    apply tsum_eq_sum
    intro n hn
    by_contra hh
    apply hn
    apply (spineTimes_finite ω hω (routeInputBox z)).mem_toFinset.mpr
    exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith [displacedStep_origin_bound D hZ (hd n) hh])
  have hi (n) : Integrable (f n) shiftLaw := by
    simp only [f,displacedStep_eq_signed_route]
    exact (integrable_routeValue D _ z i).const_mul _
  rw [integral_congr_ae htr,integral_finsetSum _ (fun n _ ↦ hi n)]
  let c := ENNReal.ofReal (5^5*(32/shiftScale D z)^5)
  calc
    _ ≤ ∑ n ∈ N, c * (latticeCube z r : Set (Site 5)).indicator 1 (Y n) :=
      enorm_sum_le_of_le _ (fun n _ ↦ meanStep_visit_le D _ _ z i (hd n) r hr)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_right (ENNReal.sum_le_tsum N) _

/-- Restricting to an event observable in the network, conditioning contracts
the integral of the squared absolute value on that same event. -/
theorem conditional_square_on {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m] A)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫⁻ t in A, ‖μ[f | m] t‖ₑ^2 ∂μ) ≤ ∫⁻ t in A, ‖f t‖ₑ^2 ∂μ := by
  have he := condExp_indicator hf hA
  have hL := eLpNorm_condExp_le_eLpNorm (m := m) (μ := μ) (A.indicator f) (by norm_num : 1 ≤ (2:ℝ≥0∞))
  rw [eLpNorm_congr_ae he] at hL
  have hpow := pow_le_pow_left' hL 2
  have eq (g : Ω → ℝ) (hg : AEStronglyMeasurable[m₀] g μ) :
      eLpNorm (A.indicator g) 2 μ ^ 2 = ∫⁻ t in A, ‖g t‖ₑ^2 ∂μ := by
    have hp := eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num) (hg.indicator (hm _ hA))
    rw [← lintegral_indicator (hm _ hA)]
    convert hp using 1
    · norm_num
    · apply lintegral_congr; intro t
      by_cases ht : t ∈ A <;> simp [ht]
  rw [eq _ (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable,eq _ hf.aestronglyMeasurable] at hpow
  exact hpow

end BRW.Simplified
