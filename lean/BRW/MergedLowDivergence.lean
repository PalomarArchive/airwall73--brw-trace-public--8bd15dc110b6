module

public import BRW.MergedLowWeights

@[expose] public section

/-! A nonsummable lower envelope outside sets of uniformly small
probability forces almost sure divergence. The errors may be dependent. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace BRW.Merged.Low

theorem mass_infinite (c : ℝ) (hc : 0 < c) :
    (∑' i, ENNReal.ofReal (c * weight i)) = ∞ := by
  have hw : (∑' i, ENNReal.ofReal (weight i)) = ∞ := by
    by_contra h
    apply weights_diverge
    simpa only [ENNReal.toReal_ofReal (weight_pos _).le] using ENNReal.summable_toReal h
  simp_rw [ENNReal.ofReal_mul hc.le,ENNReal.tsum_mul_left,hw,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

theorem divergence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hl : ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ i, μ {x | f i x < ENNReal.ofReal (c * weight i)} ≤ ε) :
    ∀ᵐ x ∂μ, (∑' i, f i x) = ∞ := by
  let S (x : Ω) := ∑' i, f i x
  have h (n : ℕ) : ∀ᵐ x ∂μ, ¬ S x ≤ n := by
    let E := {x | S x ≤ n}
    rw [ae_iff]
    simp only [not_not]
    change μ E = 0
    by_contra hn
    obtain ⟨ε,hε,he⟩ := exists_between (pos_of_ne_zero hn)
    obtain ⟨c,hc,hb⟩ := hl ε hε
    have hfin : (∫⁻ x in E, S x ∂μ) < ∞ := by
      refine (setLIntegral_mono (μ := μ) (s := E) (f := S) (g := fun _ ↦ n) measurable_const (fun _ hx ↦ hx)).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
    have hh (i : ℕ) : ENNReal.ofReal (c * weight i) * (μ E - ε) ≤ ∫⁻ x in E, f i x ∂μ := by
      let F := {x | f i x < ENNReal.ofReal (c * weight i)}
      have hF : μ F ≤ ε := hb i
      refine (mul_le_mul_right ((tsub_le_tsub_left hF (μ E)).trans le_measure_sdiff) _).trans ?_
      rw [← setLIntegral_const]
      exact (setLIntegral_mono (hf i) (fun _ hx ↦ le_of_not_gt hx.2)).trans
        (lintegral_mono_set Set.sdiff_subset)
    unfold S at hfin
    rw [lintegral_tsum (fun i ↦ (hf i).aemeasurable)] at hfin
    have htop := (ENNReal.tsum_le_tsum hh).trans_lt hfin
    rw [ENNReal.tsum_mul_right,mass_infinite c hc,ENNReal.top_mul (tsub_pos_of_lt he).ne'] at htop
    exact lt_irrefl _ htop
  filter_upwards [ae_all_iff.mpr h] with x hx
  change S x = ∞
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_ge (S x).toReal
  apply hx n
  rw [← ENNReal.ofReal_toReal hne,← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hn

end BRW.Merged.Low
