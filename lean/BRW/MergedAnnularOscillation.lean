module

public import BRW.MergedAnnularAverage

@[expose] public section

/-! Compare a long endpoint sample with a fixed measurable approximation.
The actual stabilization time can depend on the entire original tree.
Cauchy–Schwarz allows the annular weight to depend on that tree as well. -/

noncomputable section
open MeasureTheory Filter LatticeProb
open scoped ENNReal Classical Topology

namespace BRW.Merged.Annular
variable {d : ℕ} [NeZero d] {p : CriticalOffspring}
  {F : Sequence d} {V f : SpatialSample d → ℝ≥0∞}

structure Stable (p : CriticalOffspring) (F : Sequence d) (V f : SpatialSample d → ℝ≥0∞) :
    Prop where
  early : ∀ n, Early (n+1) (F n)
  measurable : Measurable V
  finite : (∫⁻ ω, V ω ^ 2 ∂spatialLaw p d) ≠ ⊤
  bound : ∀ᵐ ω ∂spatialLaw p d, ∀ n, F n ω ≤ V ω
  stable : ∀ᵐ ω ∂spatialLaw p d, ∀ᶠ n in atTop, F n ω = f ω

def error (F : Sequence d) (V : SpatialSample d → ℝ≥0∞) (i : ℕ) :=
  {ω | ∃ n ≥ i, F n ω ≠ F i ω}.indicator V

variable (h : Stable p F V f)

include h in
theorem Stable.integrals :
    Tendsto (fun n ↦ ∫⁻ ω, F n ω ∂spatialLaw p d) atTop (𝓝 (∫⁻ ω, f ω ∂spatialLaw p d)) := by
  apply tendsto_lintegral_of_dominated_convergence V (fun n ↦ (h.early n).measurable)
    (fun n ↦ h.bound.mono fun _ ha ↦ ha n)
  · have hb : (∫⁻ ω, V ω ∂spatialLaw p d) ≤ ∫⁻ ω, 1 + V ω ^ 2 ∂spatialLaw p d := by
      apply lintegral_mono
      intro ω
      rcases le_total (V ω) 1 with hl|hl
      · exact hl.trans le_self_add
      · change V ω ≤ 1 + V ω ^ 2
        rw [pow_two]
        exact (le_mul_of_one_le_right zero_le hl).trans le_add_self
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one] at hb
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h.finite⟩) hb
  · exact h.stable.mono fun _ ha ↦ tendsto_const_nhds.congr' (ha.mono fun _ he ↦ he.symm)

include h in
theorem Stable.error_measurable (i : ℕ) : Measurable (error F V i) := by
  apply h.measurable.indicator
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun n ↦ (MeasurableSet.const _).inter
    (measurableSet_eq_fun (h.early n).measurable (h.early i).measurable).compl

include h in
theorem Stable.error_square : Tendsto
    (fun i ↦ ∫⁻ ω, error F V i ω ^ 2 ∂spatialLaw p d) atTop (𝓝 0) := by
  rw [← show (∫⁻ _ : SpatialSample d, (0 : ℝ≥0∞) ∂spatialLaw p d) = 0 by simp]
  apply tendsto_lintegral_of_dominated_convergence (fun ω ↦ V ω ^ 2)
    (fun i ↦ (h.error_measurable i).pow_const _) _ h.finite
  · filter_upwards [h.stable] with ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.1 hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with i hi
    have he : ¬∃ n ≥ i, F n ω ≠ F i ω := fun ⟨n,hn,hne⟩ ↦
      hne ((hN n (hi.trans hn)).trans (hN i hi).symm)
    simp [error,he]
  · intro i
    exact ae_of_all _ fun ω ↦ pow_le_pow_left' (Set.indicator_le_self _ _ ω) _

def root (x : ℝ≥0∞) := x ^ (1 / (2 : ℝ))

include h in
theorem Stable.error_bound (hd : 5 ≤ d) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ i R : ℕ, 0 < R →
      (∫⁻ ω, weight R ω * error F V i ω ∂spatialLaw p d) ≤ e i := by
  obtain ⟨C,hC,hb⟩ := bounded_square p hd
  refine ⟨fun i ↦ root C * root (∫⁻ ω, error F V i ω ^ 2 ∂spatialLaw p d),?_,?_⟩
  · have hc : root C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne).ne
    have he : Tendsto (fun i ↦ root (∫⁻ ω, error F V i ω ^ 2 ∂spatialLaw p d)) atTop
        (𝓝 (root 0)) := ENNReal.continuous_rpow_const.continuousAt.tendsto.comp h.error_square
    simpa only [show root 0 = 0 from ENNReal.zero_rpow_of_pos (by norm_num),mul_zero] using
      ENNReal.Tendsto.const_mul he (Or.inr hc)
  · intro i R hR
    have hc : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
      norm_num
    have he := ENNReal.lintegral_mul_le_Lp_mul_Lq (spatialLaw p d) hc
      (measurable_weight R).aemeasurable (h.error_measurable i).aemeasurable
    have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast x 2
    simp only [hpow] at he
    exact he.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (hb R hR) (by norm_num)) _)

end BRW.Merged.Annular
