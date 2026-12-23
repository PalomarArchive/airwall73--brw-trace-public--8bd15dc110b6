module

public import BRW.MergedBands
public import BRW.MergedScaleMass
import all BRW.SimplifiedContacts

@[expose] public section

/-! The scale computation in §1.3. The order estimate counts candidate
particle pairs at graph distance at most three as in §8.2, before any
test of whether a local switch is available. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Scale
open Simplified
open private measurable_atDepth from BRW.SimplifiedContacts
variable {d : ℕ} [NeZero d]

def scalePairs (n : ℕ) (ω : SpatialSample d) :=
  ∑ w ∈ band n false ×ˢ band n true,
    pairsAt (idx n false w.1) (idx n true w.2) (height n w.1) (height n w.2) ω

def power (d n : ℕ) := ENNReal.ofReal ((n : ℝ)^(((8 : ℝ)-d)/2))

theorem power_eq {n : ℕ} (hn : 1 ≤ n) :
    power d n = (n : ℝ≥0∞)^4 * factor d n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [power,show ((8 : ℝ)-d)/2 = ↑(4 : ℕ) + -((d : ℝ)/2) by norm_num; ring,
    Real.rpow_add hn0,Real.rpow_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hn0.le,ENNReal.ofReal_natCast,factor]

theorem scale_order (p : CriticalOffspring) :
    ∃ a b : ℝ≥0∞, 0 < a ∧ b < ∞ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a * power d n ≤ (∫⁻ ω, scalePairs n ω ∂spatialLaw p d) ∧
      (∫⁻ ω, scalePairs n ω ∂spatialLaw p d) ≤ b * power d n := by
  obtain ⟨c,hc,M,hl⟩ := mass_lower (d := d)
  obtain ⟨C,hC,hu⟩ := mass_upper (d := d)
  have hlp := low_pos p
  have hup := high_finite p
  refine ⟨c * (low p * low p), 36 * (C * (high p * high p)),by positivity,
    ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hup hup)),
    M+1,fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hcard := card_band hn1
  let B := band n false ×ˢ band n true
  have h₁ : (n : ℝ≥0∞)^4 ≤ (B.card : ℝ≥0∞) := by
    have h := Nat.mul_le_mul (hcard false).1 (hcard true).1
    rw [← card_product,← pow_add] at h
    exact_mod_cast h
  have h₂ : (B.card : ℝ≥0∞) ≤ 36 * (n : ℝ≥0∞)^4 := by
    have h := Nat.mul_le_mul (hcard false).2 (hcard true).2
    rw [← card_product,show 6*n^2*(6*n^2) = 36*n^4 by ring] at h
    exact_mod_cast h
  let e := fun w : (ℕ × ℕ) × ℕ × ℕ ↦ ∫⁻ ω,
    pairsAt (idx n false w.1) (idx n true w.2) (height n w.1) (height n w.2) ω ∂spatialLaw p d
  have he (w) (hw : w ∈ B) :
      c * factor d n * (low p * low p) ≤ e w ∧ e w ≤ C * factor d n * (high p * high p) := by
    have hw' := mem_product.mp hw
    obtain ⟨hlt,hm,hM⟩ := length_bounds hn1 hw'.1 hw'.2
    rw [show e w = _ from pairs_mean p hlt (height n w.1) (height n w.2)]
    have hq := generation_bounds p (height n w.1)
    have hr := generation_bounds p (height n w.2)
    exact ⟨mul_le_mul' (hl n (by omega) _ hm hM) (mul_le_mul' hq.1 hr.1),
      mul_le_mul' (hu n hn1 _ hm) (mul_le_mul' hq.2 hr.2)⟩
  have hint : (∫⁻ ω, scalePairs n ω ∂spatialLaw p d) = ∑ w ∈ B, e w :=
    lintegral_finsetSum _ (fun _ _ ↦ measurable_atDepth _ _ _ _)
  rw [hint,power_eq hn1]
  constructor
  · refine le_trans ?_ (sum_le_sum fun w hw ↦ (he w hw).1)
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_left h₁ _)
    exact le_of_eq (by ac_rfl)
  · refine le_trans (sum_le_sum fun w hw ↦ (he w hw).2) ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_left h₂ _).trans_eq ?_
    ac_rfl

theorem reciprocal_exponents :
    ¬ Summable (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
    Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((3 : ℝ)/2)) := by
  exact ⟨by simpa only [one_div] using Real.not_summable_natCast_inv,
    Real.summable_one_div_nat_rpow.mpr (by norm_num)⟩

end BRW.Merged.Scale
