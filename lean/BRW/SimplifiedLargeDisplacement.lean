module

public import BRW.SimplifiedShiftVisits
public import BRW.SimplifiedShellVisits
import all BRW.SimplifiedDisplacement

@[expose] public section

/-! The large-displacement part of Proposition 5.3, on the actual random
observation event s(z) ≥ ceil(R^γ). -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

section Scale
variable [shiftPower : ShiftExponent]
open private height_le_cap from BRW.SimplifiedDisplacement

/-- The integer cutoff in the large- and small-displacement split of a shell. -/
def shellShiftScale (R : ℝ) : ℝ := ⌈R^(shiftPower.value)⌉₊

/-- The shell cutoff and the observed scale obey the geometric bounds used
in the Green estimate, for every real shell radius R ≥ 1. -/
theorem shellShiftScale_bounds {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ shellShiftScale R ∧ shellShiftScale R ≤ 2*R ∧
      ∀ z ∈ shellSites R, ∀ D, shiftScale D z ≤ 3*shellShiftScale R := by
  have hpos := zero_lt_one.trans_le hR
  have hRpow := Real.one_le_rpow hR shiftPower.pos.le
  have hm : R^(shiftPower.value) ≤ shellShiftScale R := Nat.le_ceil _
  refine ⟨hRpow.trans hm,?_,?_⟩
  · have hlt : shellShiftScale R < R^(shiftPower.value)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.rpow_le_self_of_one_le hR shiftPower.lt_one.le]
  · intro z hz D
    have hcap : (shiftHeight D z : ℝ) ≤ (dist z 0)^(shiftPower.value) :=
      (Nat.cast_le.mpr (height_le_cap D z)).trans (Nat.floor_le (by positivity))
    have hp := Real.rpow_le_rpow dist_nonneg (mem_filter.mp hz).2.2.le shiftPower.pos.le
    rw [Real.mul_rpow (by norm_num) hpos.le] at hp
    have h₂ := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) shiftPower.lt_one.le
    unfold shiftScale
    linarith [mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hRpow)]

/-- Contribution of the large-displacement sites in the half-open shell to
the conditional current's positive-bond energy. -/
def largeShellEnergy (p : CriticalOffspring) (R : ℝ) (t : ShiftSample) : ℝ≥0∞ :=
  ∑ i : Fin 5, ∑ z ∈ shellSites R, if shellShiftScale R ≤ shiftScale (shiftObservation t) z
    then ENNReal.ofReal ((conditionalSpineFlow p t z i)^2) else 0

/-- Expected energy on a single large-scale event is controlled by squared
spinal visits with the factor m⁻¹⁰ from averaging before conditioning. -/
theorem largeSite_energy_le (p : CriticalOffspring) {R : ℝ} (hR : 1 ≤ R) {z : Site 5} (hz : z ∈ shellSites R) (i : Fin 5) :
    let m := shellShiftScale R
    (∫⁻ t in {t : ShiftSample | m ≤ shiftScale (shiftObservation t) z}, ‖conditionalSpineFlow p t z i‖ₑ^2 ∂shiftExperiment p) ≤
      (ENNReal.ofReal (5^5*(32/m)^5))^2 *
        ∫⁻ ω, spineBoxVisits (latticeCube z (15*m)) ω ^ 2 ∂spatialLaw p 5 := by
  let m := shellShiftScale R
  let A := {t : ShiftSample | m ≤ shiftScale (shiftObservation t) z}
  let f (t : ShiftSample) := ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw
  let W := spineBoxVisits (latticeCube z (15*m))
  let μ := shiftExperiment p
  let c := ENNReal.ofReal (5^5*(32/m)^5)
  have hm := (shellShiftScale_bounds hR).1
  have hA : MeasurableSet[shiftObservationSpace] A := by
    apply measurableSet_le measurable_const
    exact measurable_const.add ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
      ((measurable_shiftHeight z).comp (comap_measurable shiftObservation)))
  have hA' := measurable_shiftObservation.comap_le _ hA
  have he := conditionalSpineFlow_of_shiftAverage p z i
  have hbound : ∀ᵐ t ∂μ.restrict A, ‖f t‖ₑ ≤ c * W t.1.1 := by
    filter_upwards [ae_restrict_mem hA',ae_restrict_of_ae ((shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5)))] with t ht hω
    have hscale := (shellShiftScale_bounds hR).2.2 z hz (shiftObservation t)
    apply (shiftAverage_visit_le t.1.1 hω (shiftObservation t) z i (15*m) (by change _ ≤ 3*m at hscale; linarith)).trans
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hdiv : 32/shiftScale (shiftObservation t) z ≤ 32/m :=
      div_le_div_of_nonneg_left (by norm_num) (by change 0 < shellShiftScale R; linarith) ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold shiftScale; positivity) hdiv 5) (by norm_num)
  change (∫⁻ t in A, ‖conditionalSpineFlow p t z i‖ₑ^2 ∂μ) ≤ _
  calc
    _ = ∫⁻ t in A, ‖μ[f | shiftObservationSpace] t‖ₑ^2 ∂μ :=
      lintegral_congr_ae ((ae_restrict_of_ae he).mono fun t h ↦ congrArg (fun a : ℝ ↦ ‖a‖ₑ^2) h.symm)
    _ ≤ ∫⁻ t in A, ‖f t‖ₑ^2 ∂μ := conditional_square_on measurable_shiftObservation.comap_le hA (integrable_shiftAverage p z i)
    _ ≤ ∫⁻ t in A, c^2 * (W t.1.1)^2 ∂μ := lintegral_mono_ae (hbound.mono fun t ht ↦ (pow_le_pow_left' ht 2).trans_eq (mul_pow _ _ _))
    _ ≤ ∫⁻ t, c^2 * (W t.1.1)^2 ∂μ := setLIntegral_le_lintegral _ _
    _ = _ := by rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      (shiftExperiment_tree p).lintegral_comp ((measurable_spineBoxVisits _).pow_const 2)]

/-- The large-displacement term for the exact cutoff m = ceil(R^γ). -/
theorem largeShellEnergy_scale : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (R : ℝ), 2 ≤ R →
    (∫⁻ t, largeShellEnergy p R t ∂shiftExperiment p) ≤ ENNReal.ofReal (C * (R^2/(shellShiftScale R)^3)) := by
  obtain ⟨B,hB,hvis⟩ := shell_visits_square_bound
  let L : ℝ := (5^5 * 32^5)^2
  refine ⟨5*L*B, by dsimp [L]; positivity, fun p R hR ↦ ?_⟩
  let m := shellShiftScale R
  have hR' : 1 ≤ R := by linarith
  obtain ⟨hm,hmr,_⟩ := shellShiftScale_bounds hR'
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let c := ENNReal.ofReal (5^5*(32/m)^5)
  let V (z : Site 5) := ∫⁻ ω, spineBoxVisits (latticeCube z (15*m)) ω ^ 2 ∂spatialLaw p 5
  let A (z : Site 5) := {t : ShiftSample | m ≤ shiftScale (shiftObservation t) z}
  have hA (z) : MeasurableSet (A z) := measurableSet_le measurable_const
    (measurable_const.add ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp ((measurable_shiftHeight z).comp measurable_shiftObservation)))
  let E (i : Fin 5) (z : Site 5) (t : ShiftSample) := ‖conditionalSpineFlow p t z i‖ₑ^2
  have hE (i z) : Measurable (E i z) := ((stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable.enorm).pow_const _
  have he (t) : largeShellEnergy p R t = ∑ i, ∑ z ∈ shellSites R, (A z).indicator (E i z) t := by
    simp only [largeShellEnergy,A,Set.indicator_apply,Set.mem_ofPred_eq,E,Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,m]
  simp_rw [he,lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun z _ ↦ (hE i z).indicator (hA z)),
    lintegral_finsetSum _ (fun z _ ↦ (hE _ z).indicator (hA z)),lintegral_indicator (hA _)]
  calc
    _ ≤ ∑ _i : Fin 5, ∑ z ∈ shellSites R, c^2 * V z := sum_le_sum fun i _ ↦ sum_le_sum fun z hz ↦ largeSite_energy_le p hR' hz i
    _ = 5 * (c^2 * (∑ z ∈ shellSites R, V z)) := by rw [← mul_sum]; simp
    _ ≤ 5 * (c^2 * ENNReal.ofReal (B*m^7*R^2)) := mul_le_mul_right (mul_le_mul_right (hvis p R m hR' hm hmr) _) _
    _ ≤ _ := by
      rw [show (5 : ℝ≥0∞) = ENNReal.ofReal (5:ℝ) by norm_num, show c = _ from rfl,
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by change _ = (5*L*B)*(R^2/m^3); dsimp [L]; field_simp)

end Scale

/-- At the balancing exponent the first term is at most R⁻¹ᐟ⁴. -/
theorem largeScale_rate {R : ℝ} (hR : 2 ≤ R) :
    R^2/(shellShiftScale R)^3 ≤ R^(-(1:ℝ)/4) := by
  let m := shellShiftScale R
  have hR₀ : 0 < R := by linarith
  have hm' : 0 < m := zero_lt_one.trans_le (shellShiftScale_bounds (by linarith : 1 ≤ R)).1
  have hpow : R^(-(1:ℝ)/4) * (R^((3:ℝ)/4))^3 = R^2 := by
    rw [← Real.rpow_mul_natCast hR₀.le,← Real.rpow_add hR₀]; norm_num
  have h3 : (R^((3:ℝ)/4))^3 ≤ m^3 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  exact (div_le_iff₀ (by positivity : 0 < m^3)).mpr (hpow.symm.le.trans
    (mul_le_mul_of_nonneg_left h3 (by positivity)))

/-- For every R ≥ 2 the expected large-displacement part of the actual shell
energy is at most C R⁻¹ᐟ⁴. No spatial independence of the shifts is used. -/
theorem largeShellEnergy_bound : ∃ C : ℝ, 0 < C ∧ ∀ (p : CriticalOffspring) (R : ℝ), 2 ≤ R →
    (∫⁻ t, largeShellEnergy p R t ∂shiftExperiment p) ≤ ENNReal.ofReal (C * R^(-(1:ℝ)/4)) := by
  obtain ⟨C,hC,h⟩ := largeShellEnergy_scale
  exact ⟨C,hC,fun p R hR ↦ (h p R hR).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (largeScale_rate hR) hC.le))⟩

end BRW.Simplified
