module

public import BRW.MergedBlocks
public import BRW.MergedContacts
public import BRW.MergedContactTight
import all BRW.RecurrenceContacts

@[expose] public section

/-! The block Cauchy–Schwarz and Fatou argument of §8.3. No independence
assumption between successes and the spatial contact counts is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical Topology ENNReal

namespace BRW.Merged
open Recurrence Simplified
open BRW.Recurrence (blockSum)
open private blockSum_tendsto_zero from BRW.RecurrenceContacts

variable {Ω : Type*} (E : ℕ → Set Ω) (P : ℕ → Ω → ℝ≥0∞)

def cost (n : ℕ) (w : Ω) := (E n).indicator (fun v ↦ (2 * P n v)⁻¹) w

def contactsBlock (N : ℕ) (w : Ω) := ∑ j ∈ range N, P (N+j) w

def hitsBlock (N : ℕ) (w : Ω) := ∑ j ∈ range N, (E (N+j)).indicator (1 : Ω → ℝ) w

/-- Clearing denominators in the block inequality. Only on the putative
convergence event and blocks with bounded contacts do we need real values. -/
theorem block_cs (N : ℕ) (w : Ω) (hfin : ∑' n, cost E P n w ≠ ⊤)
    (hblock : contactsBlock P N w ≠ ⊤) :
    hitsBlock E N w ^ 2 ≤ blockSum (fun n ↦ (cost E P n w).toReal) N *
        (2 * (contactsBlock P N w).toReal) := by
  have ht := ENNReal.sum_ne_top.mp (show (∑ j ∈ range N, P (N+j) w) ≠ ⊤ from hblock)
  rw [contactsBlock, ENNReal.toReal_sum ht, mul_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul (range N)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  intro j hj
  by_cases h : w ∈ E (N+j)
  · have hn : P (N+j) w ≠ 0 := by
      intro hz
      have hh := ENNReal.ne_top_of_tsum_ne_top hfin (N+j)
      simp [cost,h,hz] at hh
    have hp : 0 < (P (N+j) w).toReal := ENNReal.toReal_pos hn (ht j hj)
    simp [cost,h, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_inv_rev]
    field_simp
    exact le_rfl
  · simp [h,cost]

private theorem convergence_forces_large_blocks (w : Ω) (K : ℕ) {a : ℝ} (ha : 0 < a)
    (hden : Tendsto (fun N : ℕ ↦ hitsBlock E N w / N) atTop (𝓝 a))
    (hfin : ∑' n, cost E P n w ≠ ⊤) :
    ∀ᶠ N : ℕ in atTop, (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 < contactsBlock P N w := by
  have hzero := blockSum_tendsto_zero (ENNReal.summable_toReal hfin)
  have ht := (hzero.mul_const (2 * (K:ℝ)))
  rw [zero_mul] at ht
  have hp : 0 < a^2/2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually_lt_const hp,
    (hden.pow 2).eventually_const_lt (u := a^2/2) (by linarith)] with N hN hs hl
  by_contra! he
  have hf : (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have hb := block_cs E P N w hfin (ne_top_of_le_ne_top hf he)
  have hr := ENNReal.toReal_mono hf he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at hr
  have hne : 0 ≤ blockSum (fun n ↦ (cost E P n w).toReal) N :=
    sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlarge := lt_trans hs hl
  rw [div_pow,lt_div_iff₀ (by positivity)] at hlarge
  have hle := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) hne)
  linarith only [hle,hlarge]

variable [MeasurableSpace Ω]

/-- Fatou converts uniform tightness of entire blocks into almost sure
divergence of the inverse-contact costs on a positive-density set. -/
theorem costs_diverge {μ : Measure Ω} (hE : ∀ n, MeasurableSet (E n))
    (hP : ∀ n, Measurable (P n)) {a : ℝ} (ha : 0 < a)
    (hden : ∀ᵐ w ∂μ, Tendsto (fun N : ℕ ↦ hitsBlock E N w / N) atTop (𝓝 a))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      μ {w | (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 < contactsBlock P N w} ≤ ε) :
    ∀ᵐ w ∂μ, ∑' n, cost E P n w = ⊤ := by
  let A := {w | ∑' n, cost E P n w ≠ ⊤}
  have hA : MeasurableSet A := by
    apply MeasurableSet.compl
    apply measurableSet_eq_fun _ measurable_const
    exact Measurable.tsum fun n ↦ (measurable_const.mul (hP n)).inv.indicator (hE n)
  apply ae_iff.mpr
  change μ A = 0
  apply le_antisymm _ zero_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨K,_,hK⟩ := htight ε hε
  let B (N : ℕ) := {w | (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 < contactsBlock P N w}
  have hB (N) : MeasurableSet (B N) :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun j _ ↦ hP (N+j)))
  let I (N) := (B N).indicator (1 : Ω → ℝ≥0∞)
  calc
    _ = ∫⁻ w, A.indicator (1 : Ω → ℝ≥0∞) w ∂μ := (lintegral_indicator_one hA).symm
    _ ≤ ∫⁻ w, liminf (fun N ↦ I N w) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hden] with w hw
      by_cases h : w ∈ A
      · rw [Set.indicator_of_mem h]
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [convergence_forces_large_blocks E P w K ha hw h] with N hn
        exact le_of_eq (Set.indicator_of_mem (show w ∈ B N from hn) _).symm
      · simp [h]
    _ ≤ liminf (fun N ↦ ∫⁻ w, I N w ∂μ) atTop :=
      lintegral_liminf_le (fun N ↦ measurable_one.indicator (hB N))
    _ ≤ ε := by
      apply liminf_le_of_frequently_le'
      refine Eventually.frequently ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      rw [show (∫⁻ w, I N w ∂μ) = μ (B N) from lintegral_indicator_one (hB N)]
      exact hK N hN

/-- Spatial projection may be enriched by arbitrary marks, without
changing the law of the contact counts. -/
theorem contact_costs_diverge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring)
    {π : Ω → SpatialSample d} (hπ : MeasurePreserving π μ (spatialLaw p d))
    {S : ℕ → Set Ω} (hs : SuccessfulBlocks μ S) :
    ∀ᵐ w ∂μ, ∑' n, cost (successes S) (fun k z ↦ blockContactCount k (π z)) n w = ⊤ := by
  obtain ⟨ha,hden⟩ := positive_density hs
  apply costs_diverge _ _ (measurable_successes hs.measurableSet)
    (fun n ↦ (measurable_contacts n).comp hπ.measurable) ha hden
  intro ε hε
  obtain ⟨K,hk,hK⟩ := Contact.tight hd p ε hε
  refine ⟨K,hk,fun N hN ↦ ?_⟩
  let B := {w : SpatialSample d | (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 <
    ∑ j : Fin N, blockContactCount (N+j.val) w}
  have hm : MeasurableSet B :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_contacts _)
  refine le_trans (measure_mono (t := π ⁻¹' B) ?_) ((hπ.measure_preimage hm.nullMeasurableSet).le.trans (hK N hN))
  intro w hw
  change (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 < ∑ j : Fin N, blockContactCount (N+j.val) (π w)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ blockContactCount (N+j) (π w)) N]
  exact hw

end BRW.Merged
