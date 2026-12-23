module

public import BRW.SimplifiedLocalRecords
public import BRW.MergedLocalTruncation

@[expose] public section

/-! Mean and uniform truncation estimates for real local sums. Auxiliary
randomness can have any common probability law. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Topology Classical
namespace BRW.Merged
open Simplified Simplified.Local

variable {d : ℕ} [NeZero d] {Z : Type*} [MeasurableSpace Z] {η : Measure Z} [IsProbabilityMeasure η]

theorem measurable_box (Q : Finset (Site d)) : Measurable (boxCount Q) :=
  Measurable.tsum (measurable_visitsAt Q)

theorem finite_box_mean (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {R : ℕ} (hR : 0 < R) : (∫⁻ r, boxCount Q r ∂finiteSpineLaw p R) < ∞ := by
  let _ := finiteSpineLaw_isProbability (d := d) p (by omega) hR
  obtain ⟨K,h⟩ := boxCount_uniformIntegrable p hd Q (show (0 : ℝ≥0∞) < 1 by exact zero_lt_one)
  calc
    _ ≤ ∫⁻ r, (K : ℝ≥0∞) + (if (K : ℝ≥0∞) < boxCount Q r then boxCount Q r else 0)
        ∂finiteSpineLaw p R := lintegral_mono fun r ↦ by
          split
          · exact le_add_self
          · simpa using (le_of_not_gt (by assumption) : boxCount Q r ≤ K)
    _ < ∞ := by
      rw [lintegral_add_left measurable_const]
      exact ENNReal.add_lt_top.mpr ⟨by simp, (h hR).trans ENNReal.one_lt_top⟩

def particleCount (Q : Finset (Site d)) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑ v ∈ Q, particleLocalTime 0 ω v

theorem measurable_count (Q : Finset (Site d)) : Measurable (particleCount Q) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_particleLocalTime _ _

theorem count_mean (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d)) :
    (∫⁻ ω, particleCount Q ω ∂spatialLaw p d) < ∞ := by
  obtain ⟨C,_,h⟩ := meanLocalTime_pointwise p hd
  rw [particleCount_eq]
  exact ENNReal.sum_lt_top.mpr fun v _ ↦ (h 0 v).trans_lt ENNReal.ofReal_lt_top
  where
    particleCount_eq : (∫⁻ ω, particleCount Q ω ∂spatialLaw p d) =
        ∑ v ∈ Q, meanLocalTime p 0 v :=
      lintegral_finsetSum _ fun _ _ ↦ measurable_particleLocalTime _ _

theorem integrable_from_count {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : X → ℝ≥0∞} (hA : Measurable A) (hfin : (∫⁻ x, A x ∂μ) < ∞)
    {F : X × Z → ℝ} (hF : Measurable F) {C : ℝ}
    (h : ∀ᵐ w ∂μ.prod η, ENNReal.ofReal |F w| ≤ ENNReal.ofReal C * A w.1) :
    Integrable F (μ.prod η) := by
  refine ⟨hF.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine (lintegral_mono_ae h).trans_lt ?_
  erw [lintegral_const_mul _ (show Measurable (fun w : X × Z ↦ A w.1) from hA.comp measurable_fst),
    (measurePreserving_fst (μ := μ) (ν := η)).lintegral_comp hA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem count_UI (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {F : SpineRecord d × Z → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ R : ℕ, 0 < R → ∀ᵐ w ∂(finiteSpineLaw p R).prod η,
      ENNReal.ofReal |F w| ≤ ENNReal.ofReal C * boxCount Q w.1)
    (ε : ℝ) (hε : 0 < ε) : ∃ B : ℝ, ∀ M ≥ B, ∀ n : ℕ,
      (∫⁻ w, ENNReal.ofReal (F w - min (F w) M) ∂(finiteSpineLaw p (n+1)).prod η) <
        ENNReal.ofReal ε := by
  have hδ : 0 < ε / (C+1) := by positivity
  obtain ⟨K,hK⟩ := boxCount_uniformIntegrable p hd Q (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨C * K,fun M hM n ↦ ?_⟩
  let _ := finiteSpineLaw_isProbability (d := d) p (by omega) (Nat.succ_pos n)
  let T (r : SpineRecord d) := if (K : ℝ≥0∞) < boxCount Q r then boxCount Q r else 0
  have hT : Measurable T := Measurable.ite (measurableSet_lt measurable_const (measurable_box Q))
    (measurable_box Q) measurable_const
  have hm : 0 ≤ M := le_trans (by positivity) hM
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal C * T w.1 ∂(finiteSpineLaw p (n+1)).prod η := by
      apply lintegral_mono_ae
      filter_upwards [h _ (Nat.succ_pos n)] with w hw
      by_cases hlarge : (K : ℝ≥0∞) < boxCount Q w.1
      · have he : F w - min (F w) M ≤ |F w| := by
          by_cases hle : F w ≤ M
          · simpa [min_eq_left hle] using abs_nonneg (F w)
          · rw [min_eq_right (le_of_not_ge hle)]
            exact (sub_le_self _ hm).trans (le_abs_self _)
        exact (ENNReal.ofReal_le_ofReal he).trans (by simpa only [T,ite_eq_left hlarge] using hw)
      · have hv := hw.trans (mul_le_mul_right (le_of_not_gt hlarge) (ENNReal.ofReal C))
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hC.le] at hv
        have hu : F w ≤ M := (le_abs_self _).trans
          (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv).trans hM)
        simp [min_eq_left hu]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε/(C+1)) := by
      erw [lintegral_const_mul _ (show Measurable (fun w : SpineRecord d × Z ↦ T w.1) from hT.comp measurable_fst),
        (measurePreserving_fst (μ := finiteSpineLaw p (n+1)) (ν := η)).lintegral_comp hT]
      exact mul_le_mul_right (hK (Nat.succ_pos n)).le _
    _ < _ := by
      rw [← ENNReal.ofReal_mul hC.le,ENNReal.ofReal_lt_ofReal_iff hε]
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith

end BRW.Merged
