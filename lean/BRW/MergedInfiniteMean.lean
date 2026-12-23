module

public import BRW.MergedNeighbourPairs
public import BRW.MergedParity
public import BRW.OrdinaryStopping
import all BRW.OrdinaryStopping

@[expose] public section

/-! Dec23 §1.3, line 335. The unrestricted expected number of adjacent
pairs is infinite even for one fixed cut. No such expectation is used as
a bound in the truncated argument of §8. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Recurrence
open private step_dist from BRW.OrdinaryStopping

private theorem triangular_divergence (f : ℕ × ℕ × ℕ → ℝ≥0∞) (N : ℕ) (C : ℝ≥0∞) (hc : C ≠ 0)
    (h : ∀ a : ℕ, N ≤ a → ∀ b ≤ a, ∀ k ≤ a,
      ENNReal.ofReal (((a : ℝ) + 1) ^ 3)⁻¹ * C ≤ f (a,b,k)) :
    (∑' i, f i) = ∞ := by
  let u (a : ℕ) := ENNReal.ofReal ((a : ℝ) + 1)⁻¹
  have hu : (∑' a, u (a+N)) = ∞ := by
    by_contra hh
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff (N+1)).mp
    refine (ENNReal.summable_toReal hh).congr fun a ↦ ?_
    unfold u
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]
  have hb (a : ℕ) (ha : N ≤ a) : u a * C ≤ ∑' b, ∑' k, f (a,b,k) := by
    let z := ENNReal.ofReal (((a : ℝ) + 1) ^ 3)⁻¹
    calc
      _ = ∑ _b ∈ range (a+1), ∑ _k ∈ range (a+1), z * C := by
        rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        unfold u z
        rw [← ENNReal.ofReal_mul (by positivity),Nat.cast_add,Nat.cast_one]
        congr 1
        field_simp
      _ ≤ _ := by
        refine le_trans ?_ (ENNReal.sum_le_tsum (range (a+1)))
        apply sum_le_sum
        intro b h₁
        refine le_trans ?_ (ENNReal.sum_le_tsum (range (a+1)))
        exact sum_le_sum fun k h₂ ↦ h a ha b (Nat.le_of_lt_succ (mem_range.mp h₁)) k
          (Nat.le_of_lt_succ (mem_range.mp h₂))
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  apply top_unique
  calc
    ∞ = ∑' a, u (a+N) * C := by rw [ENNReal.tsum_mul_right,hu,ENNReal.top_mul hc]
    _ ≤ ∑' a, ∑' b, ∑' k, f (a+N,b,k) := ENNReal.tsum_le_tsum fun a ↦ hb _ (Nat.le_add_left _ _)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun a ↦ a + N)
      (fun _ _ h ↦ Nat.add_right_cancel h) (fun a ↦ ∑' b, ∑' k, f (a,b,k))

private theorem neighbour_mass {d : ℕ} [NeZero d] (hd : d ≤ 6) (i : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a → ∀ b ≤ a, ∀ k ≤ a,
      ENNReal.ofReal (((a : ℝ) + 1) ^ 3)⁻¹ * C ≤
        srwMass (2*a+1+(1+2*b)+(2*k+1)) 0 (unit i) := by
  obtain ⟨c,hc,N,h⟩ := gaussian_lower (d := d)
  refine ⟨ENNReal.ofReal (c / 6^3),(ENNReal.ofReal_pos.mpr (by positivity)).ne',
    N,fun a ha b hb k hk ↦ ?_⟩
  let n := 2*a+1+(1+2*b)+(2*k+1)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have hdist : dist (0 : Site d) (unit i) ≤ Real.sqrt n := by
    have hu : dist (0 : Site d) (unit i) ≤ 1 := by
      simpa only [zero_add,dirVec_eq_unit] using step_dist (0 : Site d) (i,true)
    exact hu.trans (by simpa using Real.sqrt_le_sqrt hn)
  have hp : (graphNorm ((0 : Site d) - unit i) : ZMod 2) = (n : ZMod 2) := by
    rw [zero_sub,graphNorm_neg,show graphNorm (unit i) = 1 by
      unfold graphNorm
      rw [sum_eq_single i]
      · simp [unit]
      · intro j _ h
        simp [unit,Pi.single_eq_of_ne h]
      · simp]
    simp [n,show (2 : ZMod 2) = 0 by decide]
    decide
  refine le_trans ?_ (h n (by unfold n; omega) _ _ hdist hp)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn' : (n : ℝ) ≤ 6 * ((a : ℝ) + 1) := by
    exact_mod_cast (show n ≤ 6 * (a + 1) by unfold n; omega)
  have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast hd
  calc
    _ = c * ((6 * ((a : ℝ) + 1)) ^ 3)⁻¹ := by field_simp
    _ ≤ c * ((n : ℝ) ^ 3)⁻¹ := by
      simp only [← one_div]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn' 3)) hc.le
    _ ≤ _ := by
      rw [← Real.rpow_natCast,← Real.rpow_neg (by positivity : 0 ≤ (n : ℝ))]
      push_cast
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hc.le

theorem infinite_neighbour_mean {d : ℕ} [NeZero d] (hd : 5 ≤ d) (hd' : d ≤ 6)
    (p : CriticalOffspring) (n : ℕ) :
    (∫⁻ ω, contactCount n ω ∂spatialLaw p d) = ∞ := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨C,hc,N,h⟩ := neighbour_mass hd' i
  let f (j : ℕ × ℕ × ℕ) := ∫⁻ ω, selectedPairs n j ω ∂spatialLaw p d
  have hf : (∑' j, f j) = ∞ := by
    apply triangular_divergence f N (C * (p.variance * p.variance))
      (mul_ne_zero hc (mul_ne_zero p.variance_pos.ne' p.variance_pos.ne'))
    intro a ha b hb k hk
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_left (h a ha b hb k hk) _) ?_
    have hs := depth_lower p i (show n < n+1+2*b by omega) (2*a) (2*k)
    rw [show n+1+2*b-n = 1+2*b by omega] at hs
    exact hs
  apply top_unique
  rw [← hf]
  unfold f
  rw [← lintegral_tsum (fun j ↦ (measurable_selectedPairs n j).aemeasurable)]
  exact lintegral_mono (sum_selected_le n)

end BRW.Merged
