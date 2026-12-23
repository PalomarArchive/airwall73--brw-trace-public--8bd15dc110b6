module

public import BRW.MergedDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedAnnulus

@[expose] public section

/-! The signed identity in (3.4) and convergence in mean of its density. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Topology Classical
namespace BRW.Merged
open Simplified Simplified.Local
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private prefix_site_in_cube from BRW.SimplifiedAnnulus

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

theorem density_real (R i : ℕ) (ω : SpatialSample d) :
    (density R i ω).toReal =
      (annulusGreen R (spatialSpine 0 ω i)).toReal / (annulusGreen R (0 : Site d)).toReal := by
  rw [density, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

theorem signed_prefix (hd : 5 ≤ d) {R : ℕ} (hR : 1 ≤ R) (i : ℕ)
    {F : SpineRecord d → ℝ} (hF : Measurable F) :
    (∫ r in longEnough i, F (readPrefix i r) ∂finiteSpineLaw p R) =
      ∫ ω, F (truncateSpine i ω) *
        ((annulusGreen R (spatialSpine 0 ω i)).toReal / (annulusGreen R (0 : Site d)).toReal)
          ∂spatialLaw p d := by
  have hfin : ∀ᵐ ω ∂spatialLaw p d, density R i ω < ∞ := by
    obtain ⟨D,hD,h⟩ := annulusDensity_bound hd
    exact Eventually.of_forall fun ω ↦ (h hR _).trans_lt (lt_top_iff_ne_top.mpr hD)
  rw [← integral_map_of_stronglyMeasurable (measurable_readPrefix i) hF.stronglyMeasurable,
    prefix_law, integral_map_of_stronglyMeasurable (measurable_truncateSpine i) hF.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_density R i) hfin]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [smul_eq_mul,density_real,mul_comm])

theorem reaches_prefix_ae (R i : ℕ) (hi : i ≤ R) :
    ∀ᵐ r ∂finiteSpineLaw (d := d) p R, r ∈ longEnough i := by
  unfold finiteSpineLaw
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro z hz
  apply Measure.ae_sum_iff.mpr
  intro n
  apply (ae_map_iff (measurable_truncateSpine _).aemeasurable (measurable_length i)).mpr
  filter_upwards [ae_restrict_mem (show MeasurableSet
    {ω : SpatialSample d | spatialSpine 0 ω (n+1) = z} from
      (measurableSet_endpoint (n+1) z))] with ω hw
  have hl : R < n+1 := by
    by_contra! h
    apply (Finset.mem_sdiff.mp hz).2
    rw [← show spatialSpine 0 ω (n+1) = z from hw]
    exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (((mem_latticeCube_iff_dist_le _ _ (by positivity)).mp (prefix_site_in_cube ω (n+1))).trans
        (Nat.cast_le.mpr h))
  simp [truncateSpine, show i < n+2 by omega]

theorem density_L1 (hd : 5 ≤ d) (i : ℕ) :
    Tendsto (fun R ↦ ∫ ω, |(density R i ω).toReal - 1| ∂spatialLaw p d) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := annulusGreen_ratio_bounded_of_five_le hd
  rw [← tendsto_add_atTop_iff_nat 1]
  have ht : Tendsto (fun R ↦ ∫ ω, |(density (R+1) i ω).toReal - 1| ∂spatialLaw p d)
      atTop (𝓝 (∫ _ : SpatialSample d, (0 : ℝ) ∂spatialLaw p d)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C+1)
      (fun n ↦ (((measurable_density _ _).ennreal_toReal.sub measurable_const).abs).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_abs]
      have hb := h (Nat.succ_pos n) (spatialSpine 0 ω i)
      rw [← density_real] at hb
      have hp : 0 ≤ (density (n+1) i ω).toReal := ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · filter_upwards with ω
      simp_rw [density_real]
      have hl := (annulusGreen_ratio_tendsto_of_five_le hd (spatialSpine 0 ω i)).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using (hl.sub (tendsto_const_nhds (x := (1:ℝ)))).abs
  simpa using ht

end BRW.Merged
