module

public import BRW.RecurrenceContacts
public import Mathlib.Analysis.SpecificLimits.Basic
import all BRW.RecurrenceContacts

@[expose] public section

/-! Dec23 §8.3. From independent experiments at 3m+1 to a density on
the original edge indices N ≤ n < 2N, with its factor 1/3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical Topology ENNReal

namespace BRW.Merged
open Recurrence
open BRW.Recurrence (blockMean blockSum)
open private blockMean_tendsto from BRW.RecurrenceContacts

def trialsBefore (k : ℕ) := (k+1)/3

theorem trialsBefore_tendsto : Tendsto trialsBefore atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (3*n)] with k hk
  unfold trialsBefore
  omega

theorem trialsBefore_ratio :
    Tendsto (fun k : ℕ ↦ (trialsBefore k : ℝ) / (k : ℝ)) atTop (𝓝 (1/3 : ℝ)) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / (k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlo := (tendsto_const_nhds (x := (1/3:ℝ))).sub h
  have hhi := (tendsto_const_nhds (x := (1/3:ℝ))).add h
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
    have h₁ : k ≤ 3*trialsBefore k + 3 := by unfold trialsBefore; omega
    have h₂ : (k:ℝ) ≤ 3*(trialsBefore k:ℝ) + 3 := by exact_mod_cast h₁
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
    have h₁ : 3*trialsBefore k ≤ k+1 := by unfold trialsBefore; omega
    have h₂ : 3*(trialsBefore k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast h₁
    field_simp
    linarith

variable {Ω : Type*}

def successes (S : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  if n % 3 = 1 then S (n / 3) else ∅

theorem successes_sum (S : ℕ → Set Ω) (w : Ω) (k : ℕ) :
    ∑ n ∈ range k, (successes S n).indicator (1 : Ω → ℝ) w =
      ∑ m ∈ range (trialsBefore k), (S m).indicator (1 : Ω → ℝ) w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases h : k % 3 = 1
    · have hs : trialsBefore (k+1) = trialsBefore k+1 := by unfold trialsBefore; omega
      have he : k / 3 = trialsBefore k := by unfold trialsBefore; omega
      rw [hs,sum_range_succ,successes,ite_eq_left h,he]
    · have hs : trialsBefore (k+1) = trialsBefore k := by unfold trialsBefore; omega
      simp [hs,successes,h]

variable [MeasurableSpace Ω]

theorem measurable_successes {S : ℕ → Set Ω} (h : ∀ m, MeasurableSet (S m)) (n) :
    MeasurableSet (successes S n) := by
  unfold successes
  split <;> simp [h]

/-- The normalization is by the number of original spine indices,
including those that were not tried. -/
theorem positive_density {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Set Ω} (hS : SuccessfulBlocks μ S) :
    0 < (μ (S 0)).toReal / 3 ∧
      ∀ᵐ w ∂μ, Tendsto (fun N : ℕ ↦
        (∑ j ∈ range N, (successes S (N+j)).indicator (1 : Ω → ℝ) w) / N)
          atTop (𝓝 ((μ (S 0)).toReal / 3)) := by
  have hp := ENNReal.toReal_pos hS.positive.ne' (measure_ne_top μ _)
  refine ⟨by positivity,?_⟩
  have hslln := strong_law_ae_real (fun i ↦ (S i).indicator (1 : Ω → ℝ))
    ((integrable_const (1 : ℝ)).indicator (hS.measurableSet 0)) hS.indep hS.ident
  rw [integral_indicator_one (hS.measurableSet 0)] at hslln
  filter_upwards [hslln] with w hw
  apply blockMean_tendsto (a := fun n ↦ (successes S n).indicator (1 : Ω → ℝ) w)
  have hlim := (hw.comp trialsBefore_tendsto).mul trialsBefore_ratio
  rw [← div_eq_mul_one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [trialsBefore_tendsto.eventually (eventually_gt_atTop (0:ℕ))] with k hk
  change ((∑ m ∈ range (trialsBefore k), (S m).indicator (1 : Ω → ℝ) w) /
    (trialsBefore k : ℝ)) * ((trialsBefore k : ℝ) / k) =
      (∑ n ∈ range k, (successes S n).indicator (1 : Ω → ℝ) w) / k
  have hn : (trialsBefore k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [successes_sum, ← mul_div_assoc, div_mul_cancel₀ _ hn]

end BRW.Merged
