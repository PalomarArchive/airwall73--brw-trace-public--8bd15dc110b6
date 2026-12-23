module

public import BRW.MergedLowSeries
public import Mathlib.Probability.BorelCantelli

@[expose] public section

/-! Independent trials conditional on the whole spatial ray. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter LatticeProb
open scoped ENNReal Classical

namespace BRW.Merged.Low

theorem infinitely_many {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (E : ℕ → Set A)
    (hm : ∀ n, MeasurableSet (E n)) (hs : (∑' n, μ (E n)) = ∞) :
    ∀ᵐ v ∂BranchingProcess.fieldMeasure μ, ∃ᶠ n in atTop, v n ∈ E n := by
  let Q := BranchingProcess.fieldMeasure (ι := ℕ) μ
  let T (n : ℕ) := {v : ℕ → A | v n ∈ E n}
  have ht (n) : MeasurableSet (T n) := measurable_pi_apply n (hm n)
  have hv (n) : Q (T n) = μ (E n) :=
    (measurePreserving_eval_infinitePi (fun _ ↦ μ) n).measure_preimage (hm n).nullMeasurableSet
  have hi : iIndepSet T Q := by
    apply (iIndepSet_iff_meas_biInter ht).mpr
    intro F
    have he : (⋂ n ∈ F, T n) = (F : Set ℕ).pi E := by ext v; simp [T,Set.mem_pi]
    simp_rw [he,hv]
    exact Measure.infinitePi_pi _ (fun i _ ↦ hm i)
  have hh : (∑' n, Q (T n)) = ∞ := by simp_rw [hv]; exact hs
  have hlim := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup ht)).mpr
    (measure_limsup_eq_one ht hi hh)
  filter_upwards [hlim] with v hv
  exact mem_limsup_iff_frequently_mem.mp hv

variable {d : ℕ} [NeZero d]

theorem successful_trials (p : CriticalOffspring) (hd : d ≤ 4) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ N : ℕ, ∃ i ≥ N, (input ω).2 i ∈ trial (path (input ω).1 i) := by
  let B (i : ℕ) := {u : Rays d × (ℕ → Trial d) | u.2 i ∈ trial (path u.1 i)}
  have hm (i) : MeasurableSet (B i) := by
    have he : B i = ⋃ z : Site d, {r | path r i = z} ×ˢ {v | v i ∈ trial z} := by
      ext u
      simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun z ↦
      (measurableSet_eq_fun (measurable_path i) measurable_const).prod
        (measurable_pi_apply i (measurable_trial z))
  have h : ∀ᵐ u ∂(rayLaw d).prod (BranchingProcess.fieldMeasure (trialLaw p d)),
      u ∈ limsup B atTop := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.measurableSet_limsup hm)).mpr
    filter_upwards [trial_divergence p hd] with r hr
    filter_upwards [infinitely_many (trialLaw p d) (fun i ↦ trial (path r i))
      (fun _ ↦ measurable_trial _) hr] with v hv
    exact mem_limsup_iff_frequently_mem.mpr hv
  filter_upwards [(input_law p).quasiMeasurePreserving.ae h] with ω hω
  exact frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hω)

end BRW.Merged.Low
