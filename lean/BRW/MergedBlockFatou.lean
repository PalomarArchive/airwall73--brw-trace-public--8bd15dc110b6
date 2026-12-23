module

public import BRW.MergedBlockGrowth

@[expose] public section

/-! Dec23 §8.3, the displayed Fatou estimate for each real λ ≥ 1.
This argument works directly with the convergence event in (8.1). -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace BRW.Merged.Uniform
open Simplified Simplified.Dimer
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d)

omit [NeZero d] in
theorem eventually_large {ω : SpatialSample d} (h : grows ω) (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (t^2 * (N:ℝ)^2) < mass N ω := by
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (eventually_gt_atTop (t^2))]
    with N hN hM
  have he := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp hM
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) he)).mpr he
    |>.trans_le ENNReal.ofReal_toReal_le

theorem growth_fatou (t : ℝ) :
    spatialLaw p d {ω | grows ω} ≤ liminf (fun N : ℕ ↦
      spatialLaw p d {ω | ENNReal.ofReal (t^2 * (N:ℝ)^2) < mass N ω}) atTop := by
  let B (N : ℕ) := {ω : SpatialSample d | ENNReal.ofReal (t^2 * (N:ℝ)^2) < mass N ω}
  let I (N : ℕ) := (B N).indicator (1 : SpatialSample d → ℝ≥0∞)
  have hB (N : ℕ) : MeasurableSet (B N) :=
    measurableSet_lt measurable_const (measurable_mass N)
  calc
    _ = ∫⁻ ω, {ω | grows ω}.indicator (1 : SpatialSample d → ℝ≥0∞) ω ∂spatialLaw p d :=
      (lintegral_indicator_one measurable_grows).symm
    _ ≤ ∫⁻ ω, liminf (fun N ↦ I N ω) atTop ∂spatialLaw p d := by
      apply lintegral_mono
      intro ω
      by_cases h : grows ω
      · rw [Set.indicator_of_mem (show ω ∈ {w | grows w} from h)]
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_large h t] with N hN
        exact le_of_eq (Set.indicator_of_mem (show ω ∈ B N from hN) _).symm
      · rw [Set.indicator_of_notMem (show ω ∉ {w | grows w} from h)]
        exact zero_le
    _ ≤ liminf (fun N ↦ ∫⁻ ω, I N ω ∂spatialLaw p d) atTop :=
      lintegral_liminf_le (fun N ↦ measurable_one.indicator (hB N))
    _ = _ := by
      have hi (N : ℕ) : (∫⁻ ω, I N ω ∂spatialLaw p d) = spatialLaw p d (B N) :=
        lintegral_indicator_one (hB N)
      simp only [hi, B]

theorem convergence_block_tail (h6 : 6 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      let L := liminf (fun N : ℕ ↦
        spatialLaw p d {ω | ENNReal.ofReal (t^2 * (N:ℝ)^2) < mass N ω}) atTop
      markedInputLaw p hd {Z | (∑' n, boundaryCost hd Z n) ≠ ⊤} ≤ L ∧
        L ≤ ENNReal.ofReal (C/t) := by
  obtain ⟨C,hC,htail⟩ := Contact.real_block_tail h6 p
  have hf : MeasurePreserving Prod.fst (markedInputLaw p hd) (spatialLaw p d) :=
    measurePreserving_fst (ν := auxLaw p hd)
  refine ⟨C,hC,fun t ht ↦ ⟨?_,?_⟩⟩
  · refine le_trans ?_ (growth_fatou p (d := d) t)
    rw [← hf.measure_preimage measurable_grows.nullMeasurableSet]
    exact measure_mono_ae (convergence_growth p hd (by omega))
  · apply liminf_le_of_frequently_le'
    refine Eventually.frequently ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact htail N hN t ht

/-- Send λ to infinity in the same inequality. -/
theorem series_diverges (h6 : 6 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, ∑' n, boundaryCost hd Z n = ⊤ := by
  obtain ⟨C,_,hb⟩ := convergence_block_tail p hd h6
  have ht : Tendsto (fun t : ℝ ↦ C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hzero := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hzero
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hzero
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  exact (hb t ht).1.trans (hb t ht).2

end BRW.Merged.Uniform
