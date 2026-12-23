module

public import BRW.SimplifiedVisitMoments
public import BRW.SimplifiedLargeDisplacement

@[expose] public section

/-! Fourth moments and the cost of the exceptional shell event in §5.3. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]

/-- At every site of the shell, including small-height sites, the conditional
crossing has fourth moment O(m⁸) under the actual named-tree experiment. -/
theorem shell_crossing_fourth : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (R : ℝ),
    1 ≤ R → ∀ z ∈ shellSites R, ∀ i, (∫⁻ t, ‖conditionalSpineFlow p t z i‖ₑ^4 ∂shiftExperiment p) ≤
      ENNReal.ofReal (C*(shellShiftScale R)^8) := by
  obtain ⟨B,hB,hV⟩ := cube_spine_visit_moments
  let L : ℝ := 5^5*32^5
  have hL : 0 < L := by norm_num [L]
  refine ⟨L^4*24*(B*15^2)^4,by positivity,fun p R hR z hz i ↦ ?_⟩
  let μ := shiftExperiment p
  let m := shellShiftScale R
  let f (t : ShiftSample) := ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw
  let W := spineBoxVisits (latticeCube z (15*m))
  have hm : 1 ≤ m := (shellShiftScale_bounds hR).1
  have hf : AEStronglyMeasurable f μ := (integrable_shiftAverage p z i).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ ENNReal.ofReal L * W t.1.1 := by
    filter_upwards [(shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5))] with t hω
    have hc : shiftScale (shiftObservation t) z ≤ 3*m := (shellShiftScale_bounds hR).2.2 z hz _
    apply (shiftAverage_visit_le t.1.1 hω (shiftObservation t) z i (15*m) (by linarith)).trans
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hs : 1 ≤ shiftScale (shiftObservation t) z := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) hs) _) (by norm_num)
  have eq (g : ShiftSample → ℝ) (hg : AEStronglyMeasurable g μ) :
      eLpNorm g 4 μ ^ 4 = ∫⁻ t, ‖g t‖ₑ^4 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4:ℝ≥0)) (by norm_num) hg
  have he := conditionalSpineFlow_of_shiftAverage p z i
  have hcond := eLpNorm_condExp_le_eLpNorm (m := shiftObservationSpace) (μ := μ) f (by norm_num : 1 ≤ (4:ℝ≥0∞))
  have h := pow_le_pow_left' hcond 4
  rw [eq _ (stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).aestronglyMeasurable,eq _ hf] at h
  calc
    _ = ∫⁻ t, ‖μ[f | shiftObservationSpace] t‖ₑ^4 ∂μ :=
      lintegral_congr_ae (he.mono fun t ht ↦ congrArg (fun x : ℝ ↦ ‖x‖ₑ^4) ht.symm)
    _ ≤ _ := h
    _ ≤ ∫⁻ t, (ENNReal.ofReal L)^4 * (W t.1.1)^4 ∂μ :=
      lintegral_mono_ae (hbound.mono fun t hh ↦ (pow_le_pow_left' hh 4).trans_eq (mul_pow _ _ _))
    _ = (ENNReal.ofReal L)^4 * ∫⁻ ω, (W ω)^4 ∂spatialLaw p 5 := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      exact congrArg _ ((shiftExperiment_tree p).lintegral_comp ((measurable_spineBoxVisits _).pow_const 4))
    _ ≤ _ := mul_le_mul_right (hV p z (15*m) (by linarith) 4) _
    _ = _ := by
      rw [show (4 : ℕ).factorial = 24 from rfl,Nat.cast_ofNat]
      rw [← ENNReal.ofReal_pow hL.le,← ENNReal.ofReal_pow (by positivity),
        show (24:ℝ≥0∞) = ENNReal.ofReal (24:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- For any measurable event the shell energy on that event costs at most
C R⁵ m⁴ times its square-root probability. -/
theorem shell_energy_on_event : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (R : ℝ), 1 ≤ R →
    ∀ A : Set ShiftSample, MeasurableSet A →
      (∫⁻ t in A, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C*R^5*(shellShiftScale R)^4) * (shiftExperiment p A) ^ (1/(2:ℝ)) := by
  obtain ⟨B,hB,h4⟩ := shell_crossing_fourth
  refine ⟨5*5^5*Real.sqrt B,by positivity,fun p R hr A hA ↦ ?_⟩
  let μ := shiftExperiment p
  let m := shellShiftScale R
  let P := (μ A)^(1/(2:ℝ))
  have hm : 1 ≤ m := (shellShiftScale_bounds hr).1
  let c := ENNReal.ofReal (Real.sqrt B*m^4)
  let f (z : Site 5) (i : Fin 5) (t : ShiftSample) := ‖conditionalSpineFlow p t z i‖ₑ^2
  have hf z i : Measurable (f z i) :=
    (stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable.enorm.pow_const 2
  have hsite z (hz : z ∈ shellSites R) (i) : (∫⁻ t in A, f z i t ∂μ) ≤ c * P := by
    let g := A.indicator (1 : ShiftSample → ℝ≥0∞)
    have hg : Measurable g := measurable_one.indicator hA
    have hc : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]; norm_num
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hf z i).aemeasurable hg.aemeasurable
    have hfg (t) : (f z i * g) t = A.indicator (f z i) t := by by_cases ht : t ∈ A <;> simp [g,ht]
    have hgg (t) : (g t)^(2:ℝ) = g t := by by_cases ht : t ∈ A <;> simp [g,ht]
    have hff (t) : (f z i t)^(2:ℝ) = ‖conditionalSpineFlow p t z i‖ₑ^4 := by
      rw [show (2:ℝ) = (2:ℕ) from rfl,ENNReal.rpow_natCast]; simp [f,← pow_mul]
    simp_rw [hfg,hgg,hff,lintegral_indicator hA] at h
    rw [show (∫⁻ t, g t ∂μ) = μ A from lintegral_indicator_one hA] at h
    apply h.trans
    apply mul_le_mul_left
    apply (ENNReal.rpow_le_rpow (h4 p R hr z hz i) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_mul hB.le]
    change ENNReal.ofReal (_ * Real.sqrt (m^8)) = c
    rw [show m^8 = (m^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card (filter_subset (fun z : Site 5 ↦ R ≤ dist z 0 ∧ dist z 0 < 2*R) (latticeCube 0 (2*R))))
  have hs : ((shellSites R).card : ℝ) ≤ (5*R)^5 := hcard.trans ((card_latticeCube_le (0 : Site 5) (r := 2*R) (by positivity)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _))
  change (∫⁻ t in A, ∑ i, ∑ z ∈ shellSites R, ENNReal.ofReal ((conditionalSpineFlow p t z i)^2) ∂μ) ≤ _
  have he (t z i) : ENNReal.ofReal ((conditionalSpineFlow p t z i)^2) = f z i t := by
    simp [f,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _)]
  simp_rw [he,lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun z _ ↦ hf z i),
    lintegral_finsetSum _ (fun z _ ↦ hf z _)]
  calc
    _ ≤ ∑ _i : Fin 5, ∑ _z ∈ shellSites R, c*P := sum_le_sum fun i _ ↦ sum_le_sum fun z hz ↦ hsite z hz i
    _ = 5 * (((shellSites R).card : ℝ≥0∞)*c) * P := by simp [mul_assoc]
    _ ≤ (5*ENNReal.ofReal ((5*R)^5)*c)*P := by
      rw [← ENNReal.ofReal_natCast,← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hs) _) _) _
    _ = _ := by
      rw [show (5:ℝ≥0∞) = ENNReal.ofReal (5:ℝ) by norm_num,show c = _ from rfl,
        ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring

end BRW.Simplified
