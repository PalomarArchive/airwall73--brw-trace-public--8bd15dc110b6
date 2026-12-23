module

public import BRW.MergedQuadratic
public import BRW.SimplifiedShellVisits
public import BRW.MergedSpineSteps

@[expose] public section

/-! The δ = 0 endpoint in §1.1 has deterministic one-child genealogy.
The expected number of distinct sites in the cube is bounded by the
ordinary walk Green sum. Fatou and the ramp test imply recurrence
of simple random walk on this trace. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Thin
open Simplified

def line : KestenSample := (fun _ ↦ ⟨1,0⟩,fun _ ↦ 1)

def sample (δ : StepField 5) : SpatialSample 5 := (line,δ)

theorem line_mem (w : List ℕ) : w ∈ kestenTree line ↔ w = spine line w.length := by
  refine ⟨?_,fun h ↦ by rw [h]; exact spine_mem_kestenTree line _⟩
  induction w using List.reverseRecOn with
  | nil => exact fun _ ↦ rfl
  | append_singleton u i ih =>
    intro h
    obtain ⟨hu,hi⟩ := (child_mem_ordinaryTree _ _ _).mp h
    have hd : kestenDegree line u = 1 := by unfold kestenDegree; split <;> rfl
    rw [hd] at hi
    rw [List.length_append,List.length_singleton,spine,← ih hu,show i = 0 by omega]
    rfl

theorem line_steps : MeasurePreserving (fun δ : StepField 5 ↦ spineDirections (sample δ))
    (edgeStepLaw 5) (Measure.infinitePi fun _ : ℕ ↦ stepLaw 5) := by
  refine ⟨Measurable.of_eval fun n ↦ measurable_pi_apply (spine line (n+1)),?_⟩
  apply Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ stepLaw 5)
    (f := fun n : ℕ ↦ spine line (n+1))
  intro i j h
  simpa using congrArg List.length h

def reaches (x : Site 5) := {δ | x ∈ visitedSites 0 (sample δ)}

theorem reaches_eq (x : Site 5) :
    reaches x = ⋃ n : ℕ, {δ : StepField 5 | position 0 δ (spine line n) = x} := by
  ext δ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w.length,by rw [Set.mem_setOf_eq,← (line_mem w).mp hw]; exact he⟩
  · rintro ⟨n,h⟩
    exact ⟨_,spine_mem_kestenTree line n,h⟩

theorem measurable_reaches (x : Site 5) : MeasurableSet (reaches x) := by
  rw [reaches_eq]
  exact .iUnion fun _ ↦ measurableSet_eq_fun (measurable_position _ _) measurable_const

theorem reach_bound (x : Site 5) : edgeStepLaw 5 (reaches x) ≤ srwGreen 0 x := by
  rw [reaches_eq]
  refine (measure_iUnion_le _).trans_eq (tsum_congr fun n ↦ ?_)
  rw [position_mass_eq,length_spine]

def volumeAt (n : ℕ) (δ : StepField 5) := ((sites (sample δ) n).card : ℝ≥0∞)

theorem volumeAt_eq (n : ℕ) (δ : StepField 5) :
    volumeAt n δ = ∑ x ∈ latticeCube 0 (2*(n : ℝ)+1), (reaches x).indicator 1 δ := by
  simp [Set.indicator_apply,volumeAt,sites,reaches,← sum_filter]

theorem measurable_volumeAt (n : ℕ) : Measurable (volumeAt n) := by
  simp_rw [show volumeAt n = fun δ ↦ _ from funext (volumeAt_eq n)]
  exact Finset.measurable_sum _ fun x _ ↦ measurable_one.indicator (measurable_reaches x)

theorem volume_mean (n : ℕ) :
    (∫⁻ δ, volumeAt n δ ∂edgeStepLaw 5) ≤
      ∑ x ∈ latticeCube (0 : Site 5) (2*(n : ℝ)+1), srwGreen 0 x := by
  simp_rw [volumeAt_eq]
  rw [lintegral_finsetSum _ (fun x _ ↦ measurable_one.indicator (measurable_reaches x))]
  exact sum_le_sum fun x _ ↦ (lintegral_indicator_one (measurable_reaches x)).le.trans (reach_bound x)

theorem scaled_eq (n : ℕ) (δ : StepField 5) :
    scaled (sample δ) n = volumeAt n δ * ENNReal.ofReal (((n : ℝ)^2)⁻¹) := by
  rw [scaled,div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  rfl

theorem line_recurrent : ∀ᵐ δ ∂edgeStepLaw 5, firstReturn (sample δ) = 1 := by
  obtain ⟨C,hC,h⟩ := cube_spine_green_bound
  let f (n : ℕ) (δ : StepField 5) := scaled (sample δ) n
  have hm (n : ℕ) : Measurable (f n) := by
    unfold f
    simp_rw [scaled_eq]
    exact (measurable_volumeAt n).mul_const _
  have hi : (∫⁻ δ, liminf (fun n ↦ f n δ) atTop ∂edgeStepLaw 5) ≤ ENNReal.ofReal (9*C) := by
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : 0 < (n : ℝ)^2 := by positivity
    unfold f
    simp_rw [scaled_eq]
    rw [lintegral_mul_const _ (measurable_volumeAt _),ENNReal.ofReal_inv_of_pos hp,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr
    refine (volume_mean n).trans ((h 0 0 _ (by linarith)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n : ℝ)+1)
        (by linarith : 2*(n : ℝ)+1 ≤ 3*n) 2) hC.le]
  exact (ae_lt_top (Measurable.liminf hm) (hi.trans_lt ENNReal.ofReal_lt_top).ne).mono
    fun δ hδ ↦ recurrent_of_liminf _ hδ

end BRW.Merged.Thin
