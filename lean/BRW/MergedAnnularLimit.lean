module

public import BRW.MergedAnnularPrefix
import all BRW.SimplifiedAnnulus

@[expose] public section

/-! Limit of an integrable prefix test under annular reweighting.
Disintegrate at its last spine site. The set of these sites is finite,
even though a retained bush need not have bounded height. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Annular
open Simplified
open private prefix_site_in_cube from BRW.SimplifiedAnnulus

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

theorem integral_atTime (i : ℕ) (f : SpatialSample d → ℝ≥0∞) (h : Measurable f) :
    (∫⁻ ω, f ω ∂spatialLaw p d) =
      ∑ x ∈ latticeCube 0 (i : ℝ), ∫⁻ ω in atTime i x, f ω ∂spatialLaw p d := by
  let Q := latticeCube (0 : Site d) (i : ℝ)
  have he (ω : SpatialSample d) : f ω = ∑ x ∈ Q, (atTime i x).indicator f ω := by
    simp [Set.indicator_apply,atTime,Q,prefix_site_in_cube ω i]
  refine (lintegral_congr he).trans ?_
  rw [lintegral_finsetSum _ (fun x _ ↦ h.indicator (measurable_time _ _))]
  exact sum_congr rfl fun _ _ ↦ lintegral_indicator (measurable_time _ _) f

theorem ratio_limit (hd : 5 ≤ d) (x : Site d) :
    Tendsto (fun R : ℕ ↦ (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x)
      atTop (𝓝 1) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (annulusGreen_ratio_tendsto_of_five_le hd x)
  rw [ENNReal.ofReal_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  obtain ⟨hp,_⟩ := annulusGreen_pos_lt_top (by omega : 3 ≤ d) hR (0 : Site d)
  have hx := (annulusGreen_pos_lt_top (by omega : 3 ≤ d) hR x).2
  rw [Function.comp_apply,div_eq_inv_mul,← ENNReal.toReal_inv,← ENNReal.toReal_mul]
  exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp.ne') hx.ne)

theorem Early.limit (hd : 5 ≤ d) {i : ℕ} {f : SpatialSample d → ℝ≥0∞} (h : Early i f) :
    Tendsto (fun R ↦ ∫⁻ ω, weight R ω * f ω ∂spatialLaw p d) atTop
      (𝓝 (∫⁻ ω, f ω ∂spatialLaw p d)) := by
  let Q := latticeCube (0 : Site d) (i : ℝ)
  let a (x) := ∫⁻ ω in atTime i x, f ω ∂spatialLaw p d
  let u (x : Site d) (R) := (annulusGreen R (0 : Site d))⁻¹ * annulusGreen R x * a x
  have hx (x) : Tendsto (u x) atTop (𝓝 (a x)) := by
    simpa only [one_mul,u] using ENNReal.Tendsto.mul_const
      (b := a x) (ratio_limit hd x) (Or.inl one_ne_zero)
  rw [integral_atTime p i f h.measurable]
  apply (tendsto_finsetSum Q fun x _ ↦ hx x).congr'
  filter_upwards [eventually_ge_atTop i] with R hR
  rw [integral_atTime p i (fun ω ↦ weight R ω * f ω) ((measurable_weight _).mul h.measurable)]
  exact sum_congr rfl fun x _ ↦ (h.slice p x hR).symm

end BRW.Merged.Annular
