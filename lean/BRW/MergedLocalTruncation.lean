module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! The local convergence rule of Dec23 §3.2. The finite laws may be
on a different sample space from the limiting law. Only probabilities
of superlevel sets are needed for the bounded part. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace BRW.Merged

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
  (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → ℝ} {g : Y → ℝ}

def UpperConvergence (μ : ℕ → Measure X) (ν : Measure Y) (f : X → ℝ) (g : Y → ℝ) :=
  ∀ t : ℝ, Tendsto (fun n ↦ (μ n).real {x | t ≤ f x}) atTop
    (𝓝 (ν.real {y | t ≤ g y}))

private theorem bounded_eqn {M : ℝ} (hM : 0 ≤ M) {A : Type*} [MeasurableSpace A] (ρ : Measure A) [IsProbabilityMeasure ρ]
      {u : A → ℝ} (hu : Measurable u) (hp : 0 ≤ u) :
      (∫ x, min (u x) M ∂ρ) = ∫ t in Set.Ioc 0 M, ρ.real {x | t ≤ u x} := by
    have hn : ∀ᵐ x ∂ρ, 0 ≤ min (u x) M := Eventually.of_forall fun x ↦ le_min (hp x) hM
    have hb : ∀ᵐ x ∂ρ, min (u x) M ≤ M := Eventually.of_forall fun _ ↦ min_le_right _ _
    have hi : Integrable (fun x ↦ min (u x) M) ρ :=
      Integrable.mono' (integrable_const M) (hu.min measurable_const).aestronglyMeasurable
        (by filter_upwards [hn,hb] with x hx hx' using (Real.norm_of_nonneg hx).trans_le hx')
    rw [hi.integral_eq_integral_Ioc_meas_le hn hb]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    simp only [le_min_iff,h.2,and_true]

theorem truncation_limit (hf : Measurable f) (hg : Measurable g)
    (hpos : 0 ≤ f) (hpos' : 0 ≤ g) (ht : UpperConvergence μ ν f g) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x, min (f x) M ∂μ n) atTop (𝓝 (∫ y, min (g y) M ∂ν)) := by
  simp_rw [bounded_eqn hM _ hf hpos,bounded_eqn hM ν hg hpos']
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) ?_ (integrable_const _) ?_
    (Eventually.of_forall ht)
  · intro n
    have hm : Antitone (fun t ↦ (μ n).real {x | t ≤ f x}) :=
      fun _ _ h ↦ measureReal_mono (fun _ hx ↦ h.trans hx)
    exact hm.measurable.aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun t ↦
      (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one

theorem unbounded_limit (hf : Measurable f) (hg : Measurable g)
    (hpos : 0 ≤ f) (hpos' : 0 ≤ g) (ht : UpperConvergence μ ν f g)
    (hi : ∀ n, Integrable f (μ n)) (hi' : Integrable g ν)
    (hui : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ M ≥ K, ∀ n,
      (∫⁻ x, ENNReal.ofReal (f x - min (f x) M) ∂μ n) < ENNReal.ofReal ε) :
    Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ y, g y ∂ν)) := by
  have him : Tendsto (fun k : ℕ ↦ ∫ y, min (g y) (k : ℝ) ∂ν) atTop (𝓝 (∫ y, g y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun k ↦ (hg.min measurable_const).aestronglyMeasurable) hi' ?_ ?_
    · exact fun k ↦ Eventually.of_forall fun y ↦
        (Real.norm_of_nonneg (le_min (hpos' y) (Nat.cast_nonneg k))).trans_le (min_le_left _ _)
    · filter_upwards with y
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g y))]
        with k hk using (min_eq_left hk).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨K,hK⟩ := hui _ hδ
  obtain ⟨k,hk,he⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)).and
    (Metric.tendsto_nhds.mp him _ hδ)).exists
  have hl := truncation_limit μ ν hf hg hpos hpos' ht (Nat.cast_nonneg k)
  filter_upwards [Metric.tendsto_nhds.mp hl _ hδ] with n hn
  have hnn (x : X) : 0 ≤ f x - min (f x) (k : ℝ) := sub_nonneg.mpr (min_le_left _ _)
  have hc : Integrable (fun x ↦ min (f x) (k : ℝ)) (μ n) := by
    refine Integrable.mono' (hi n) (hf.min measurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg
      (le_min (hpos x) (Nat.cast_nonneg k))).trans_le (min_le_left _ _)
  have hb := hK _ hk n
  have hsub : Integrable (fun x ↦ f x - min (f x) (k : ℝ)) (μ n) := (hi n).sub hc
  rw [← ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall hnn),
    integral_sub (hi n) hc,ENNReal.ofReal_lt_ofReal_iff hδ] at hb
  have hs := integral_mono hc (hi n) (fun _ ↦ min_le_left _ _)
  rw [Real.dist_eq] at he hn ⊢
  exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2,
    (abs_lt.mp hn).1,(abs_lt.mp hn).2])

end BRW.Merged
