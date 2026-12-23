module

public import BRW.MergedLowSecond
import all BRW.OrdinaryPoint

@[expose] public section

/-! Passing from a finite-window moment estimate to the untruncated
probability that some particle visits the indicated site. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Low
open BRW.Ord
open BRW.Ord (truncVisits moment)
open private measurable_trunc trunc_sup hit_measurable from BRW.OrdinaryPoint

theorem supported_cs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hs : ∀ t, t ∉ E → f t = 0) :
    (∫⁻ t, f t ∂μ) ^ 2 ≤ μ E * (∫⁻ t, f t ^ 2 ∂μ) := by
  let g := E.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))
  have hm : Measurable g := measurable_const.indicator hE
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (f := f) (g := g)
    hf.aemeasurable hm.aemeasurable
  have hfg (t : Ω) : (f * g) t = f t := by
    by_cases ht : t ∈ E
    · simp [g,ht]
    · simp [hs t ht]
  have hg (t : Ω) : g t ^ (2 : ℕ) = g t := by
    by_cases ht : t ∈ E <;> simp [g,ht]
  have hmass : (∫⁻ t, g t ∂μ) = μ E := lintegral_indicator_one hE
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := ENNReal.rpow_natCast a 2
  simp only [hpow] at h
  simp_rw [hfg,hg,hmass] at h
  have hu := pow_le_pow_left' h 2
  have hsqrt (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
    norm_num
  simpa only [mul_pow,hsqrt,mul_comm (μ E)] using hu

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

theorem window_hit {b : ℕ → ℝ≥0∞} (hb : ∀ i, ∀ x y : Site d, srwMass i x y ≤ b i)
    (n : ℕ) (x y : Site d) :
    window n x y ≤ law p d {t | 0 < visits x y t} * (factor p * budget b n) := by
  by_cases hz : window n x y = 0
  · rw [hz]; exact bot_le
  have hf : window n x y ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ ↦ by
    rw [srwMass_eq_srwHeat]; exact ENNReal.ofReal_ne_top
  have hs (t : Sample d) (ht : t ∉ {u | 0 < visits x y u}) : truncVisits n x y t = 0 := by
    have hi : truncVisits n x y t ≤ visits x y t := by
      rw [← trunc_sup]
      exact le_iSup (fun j ↦ truncVisits j x y t) n
    exact nonpos_iff_eq_zero.mp (hi.trans (not_lt.mp ht))
  have hc := supported_cs (law p d) (measurable_trunc n x y) (hit_measurable x y) hs
  have he := first p n x y
  simp only [moment,pow_one] at he
  rw [he] at hc
  apply (ENNReal.mul_le_mul_iff_left hz hf).mp
  rw [← pow_two]
  refine hc.trans ?_
  rw [mul_assoc, mul_comm (factor p * budget b n)]
  exact mul_le_mul_right (second p hb n x y) _

end BRW.Merged.Low
