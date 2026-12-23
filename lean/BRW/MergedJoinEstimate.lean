module

public import BRW.MergedJoinCost
public import BRW.SimplifiedEndpointPairLaw
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! The exact finite-spine reciprocal estimate of §5.3. The constants
do not depend on the upper cutoff t or the distant site z. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Simplified
open BRW.Cut (radiusMoment)
open private lintegral_radiusMoment_le lintegral_radius_excess from BRW.ProofOutsideEstimate

def strictMoment (s : ℝ) (T : Ord.Sample 5) :=
  if ENNReal.ofReal s < Ord.radius T then 1 + Ord.radius T else 0

theorem measurable_strictMoment (s : ℝ) : Measurable (strictMoment s) :=
  Measurable.ite (measurableSet_lt measurable_const Ord.measurable_radius)
    (measurable_const.add Ord.measurable_radius) measurable_const

theorem strict_moment_identity (p : CriticalOffspring) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ T, strictMoment s T ∂Ord.law p 5) =
      (1 + ENNReal.ofReal s) * Ord.law p 5 {T | ENNReal.ofReal s < Ord.radius T} +
      ∫⁻ u in Set.Ioi s, Ord.law p 5 {T | ENNReal.ofReal u < Ord.radius T}
        ∂MeasureTheory.volume := by
  let E := {T : Ord.Sample 5 | ENNReal.ofReal s < Ord.radius T}
  have hE : MeasurableSet E := measurableSet_lt measurable_const Ord.measurable_radius
  let f (T : Ord.Sample 5) (u : ℝ) : ℝ≥0∞ := {v : ℝ | ENNReal.ofReal v < Ord.radius T}.indicator 1 u
  have hf : Measurable (Function.uncurry f) := measurable_one.indicator (measurableSet_lt
    measurable_snd.ennreal_ofReal (Ord.measurable_radius.comp measurable_fst))
  have he (T) : strictMoment s T =
      E.indicator (fun _ ↦ 1 + ENNReal.ofReal s) T + ∫⁻ u in Set.Ioi s, f T u := by
    rw [show (∫⁻ u in Set.Ioi s, f T u) = Ord.radius T - ENNReal.ofReal s from
      lintegral_radius_excess s hs (Ord.radius T)]
    by_cases h : ENNReal.ofReal s < Ord.radius T
    · rw [strictMoment,ite_eq_left h,Set.indicator_of_mem (show T ∈ E from h),
        add_assoc,add_tsub_cancel_of_le h.le]
    · rw [strictMoment,ite_eq_right h,Set.indicator_of_notMem (show T ∉ E from h),
        tsub_eq_zero_of_le (le_of_not_gt h),zero_add]
  rw [lintegral_congr he,lintegral_add_left (measurable_const.indicator hE),
    lintegral_indicator_const hE,lintegral_lintegral_swap hf.aemeasurable]
  congr 1
  exact lintegral_congr fun _ ↦ lintegral_indicator_one
    (measurableSet_lt measurable_const Ord.measurable_radius)

theorem strict_moment_bound (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
    (∫⁻ T, strictMoment s T ∂Ord.law p 5) ≤ ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨A,hA,h⟩ := ordinaryRadiusTail_reffree p
  refine ⟨4*A,by positivity,fun s hs ↦ ?_⟩
  refine le_trans ?_ (lintegral_radiusMoment_le hA h hs)
  apply lintegral_mono
  intro T
  change strictMoment s T ≤ if ENNReal.ofReal s ≤ Ord.radius T then 1 + Ord.radius T else 0
  by_cases ha : ENNReal.ofReal s < Ord.radius T
  · simp [strictMoment,ha,ha.le]
  · rw [strictMoment,ite_eq_right ha]
    exact bot_le

theorem charge_given_tree (p : CriticalOffspring) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ z : Site 5, 4*(1+t) ≤ dist z 0 →
    ∀ T : Ord.Sample 5, (∫⁻ U, forestBoundaryMean z (T,U) (charge s t) ∂Ord.law p 5) ≤
      (ENNReal.ofReal B * srwGreen 0 z) * strictMoment s T := by
  obtain ⟨B,hB,h⟩ := Ord.cube_hit_mass p
  refine ⟨B,hB,fun s t hs ht z hz T ↦ ?_⟩
  refine (lintegral_mono (fun U ↦ charge_forest_le z T U hs ht)).trans ?_
  by_cases hst : ENNReal.ofReal s < Ord.radius T ∧ Ord.radius T ≤ ENNReal.ofReal t
  · let r := (Ord.radius T).toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have he : ENNReal.ofReal r = Ord.radius T :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hst.2)
    have hr' := (ENNReal.ofReal_le_ofReal_iff ht).mp (he.le.trans hst.2)
    have he' (U : Ord.Sample 5) : meets z (Ord.radius T) U ↔
        ∃ w ∈ ordinaryTree U.1, dist (position z U.2 w) 0 ≤ r := by
      simp only [meets,← he,ENNReal.ofReal_le_ofReal_iff hr]
    simp only [hst.1,hst.2,true_and,he',strictMoment,ite_true]
    refine (lintegral_indicator_one_le (μ := Ord.law p 5)
      {U | ∃ w ∈ ordinaryTree U.1, dist (position z U.2 w) 0 ≤ r}).trans
        ((h r hr z (by linarith)).trans_eq ?_)
    rw [ENNReal.ofReal_mul hB.le,ENNReal.ofReal_add zero_le_one hr,he,ENNReal.ofReal_one]
    ring
  · have hn (U : Ord.Sample 5) : ¬ (ENNReal.ofReal s < Ord.radius T ∧
        Ord.radius T ≤ ENNReal.ofReal t ∧ meets z (Ord.radius T) U) :=
      fun ha ↦ hst ⟨ha.1,ha.2.1⟩
    simp [hn]

theorem endpoint_cost (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ), 0 ≤ s → s < t → ∀ z : Site 5, 4*(1+t) ≤ dist z 0 →
    vacantPathIntegral p z (charge s t) ≤ ENNReal.ofReal (C / (1+s)) * srwGreen 0 z := by
  let q : ℝ≥0∞ := (2 * (starDim : ℝ≥0∞))/(p.μ 0)^2
  have hf : q ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (pow_ne_zero _ (leaf_probability_pos p).ne')
  obtain ⟨A,hA,ha⟩ := strict_moment_bound p
  obtain ⟨B,hB,hb⟩ := charge_given_tree p
  refine ⟨1+q.toReal*B*A,by positivity,fun s t hs hst z hz ↦ ?_⟩
  have ht := hs.trans hst.le
  rw [vacant_path_forest_pairlaw p z _ (measurable_charge hs ht),
    lintegral_prod _ (measurable_forestBoundaryMean z (charge s t)).aemeasurable]
  have he := lintegral_mono (μ := Ord.law p 5) (hb s t hs ht z hz)
  rw [lintegral_const_mul _ (measurable_strictMoment s)] at he
  refine (mul_le_mul_right (he.trans (mul_le_mul_right (ha s hs) _)) q).trans ?_
  calc
    _ = ENNReal.ofReal (q.toReal*B*(A/(1+s))) * srwGreen 0 z := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hf]
      ring
    _ ≤ _ := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end BRW.Merged.Star
