module

public import BRW.SimplifiedLargeDisplacement
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import all BRW.OrdinaryPoint

@[expose] public section

/-! Dec23 (6.11) on the common displacement experiment. The visit
majorant before conditioning has a scale factor which is measurable
with respect to the observed network. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged
open Simplified
open private green_real from BRW.OrdinaryPoint
variable [power : ShiftExponent]

def jointVisits (Q : Finset (Site 5)) (t : ShiftSample) :=
  (spineBoxVisits Q t.1.1).toReal

theorem integrable_joint_visits (p : CriticalOffspring) (Q : Finset (Site 5)) :
    Integrable (jointVisits Q) (shiftExperiment p) := by
  apply (shiftExperiment_tree p).integrable_comp_of_integrable
    (integrable_toReal_of_lintegral_ne_top (measurable_spineBoxVisits Q).aemeasurable _)
  rw [spineBoxVisits_mean]
  exact ENNReal.sum_ne_top.mpr fun z _ ↦ (green_real (by decide : 3 ≤ 5) 0 z) ▸ ENNReal.ofReal_ne_top

theorem conditional_visits (p : CriticalOffspring) {R : ℝ} (hR : 1 ≤ R)
    {z : Site 5} (hz : z ∈ shellSites R) (i : Fin 5) :
    let Q := latticeCube z (15*shellShiftScale R)
    ∀ᵐ t ∂shiftExperiment p, |conditionalSpineFlow p t z i| ≤
      5^5*(32/shiftScale (shiftObservation t) z)^5 *
        (shiftExperiment p)[jointVisits Q | shiftObservationSpace] t := by
  intro Q
  let μ := shiftExperiment p
  let f (t : ShiftSample) := ∫ Z, displacedSpineFlow t.1.1 (shiftObservation t) Z z i ∂shiftLaw
  let c (t : ShiftSample) := 5^5*(32/shiftScale (shiftObservation t) z)^5
  have hc (t) : 0 ≤ c t := by unfold c shiftScale; positivity
  have hb (t) : ‖c t‖ ≤ 5^5*(32:ℝ)^5 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hc t)]
    have h₁ : 1 ≤ shiftScale (shiftObservation t) z := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold shiftScale; positivity)
      (div_le_self (by norm_num) h₁) _) (by norm_num)
  have hm : StronglyMeasurable[shiftObservationSpace] c := by
    have hg : Measurable[shiftObservationSpace] (fun t ↦ shiftScale (shiftObservation t) z) :=
      measurable_const.add ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
        ((measurable_shiftHeight z).comp (comap_measurable shiftObservation)))
    exact (measurable_const.mul ((measurable_const.div hg).pow_const 5)).stronglyMeasurable
  have hi := integrable_joint_visits p Q
  have hh : Integrable (c * jointVisits Q) μ :=
    hi.bdd_mul (hm.mono measurable_shiftObservation.comap_le).aestronglyMeasurable
      (ae_of_all μ hb)
  have hfin : ∀ᵐ t ∂μ, spineBoxVisits Q t.1.1 ≠ ⊤ := by
    have ht : (∫⁻ ω, spineBoxVisits Q ω ∂spatialLaw p 5) ≠ ⊤ := by
      rw [spineBoxVisits_mean]
      exact ENNReal.sum_ne_top.mpr fun y _ ↦ (green_real (by decide : 3 ≤ 5) 0 y) ▸ ENNReal.ofReal_ne_top
    exact (shiftExperiment_tree p).quasiMeasurePreserving.ae
      ((ae_lt_top (measurable_spineBoxVisits Q) ht).mono fun _ h ↦ h.ne)
  have hbound : |f| ≤ᵐ[μ] c * jointVisits Q := by
    filter_upwards [hfin,(shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5))] with t ht hω
    have hs := (shellShiftScale_bounds hR).2.2 z hz (shiftObservation t)
    have h : ‖f t‖ₑ ≤ ENNReal.ofReal (c t) * spineBoxVisits Q t.1.1 :=
      shiftAverage_visit_le t.1.1 hω _ z i _ (by linarith)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) h
    rw [Real.enorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc t)] at he
    exact he
  have hf : Integrable f μ := integrable_shiftAverage p z i
  have hm₁ := abs_condExp_ae_le_condExp_abs (μ := μ) (m := shiftObservationSpace) f
  have hm₂ := condExp_mono (m := shiftObservationSpace) hf.abs hh hbound
  have he := condExp_mul_of_stronglyMeasurable_left hm hh hi
  filter_upwards [conditionalSpineFlow_of_shiftAverage p z i,hm₁,hm₂,he] with t h₀ h₁ h₂ h₃
  rw [← h₀]
  exact h₁.trans (h₂.trans_eq h₃)

end BRW.Merged
