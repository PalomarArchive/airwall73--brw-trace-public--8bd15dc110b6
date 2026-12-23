module

public import BRW.MergedWalkSquare

@[expose] public section

/-! The test equals one on any prescribed finite part for large k.
For fixed k its support on the random trace is almost surely finite.
Its quadratic variation has bounded expectation, independently of k. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
variable {V : Type*} {g : V → ℝ≥0∞}

def capped (g : V → ℝ≥0∞) (k : ℕ) (x : V) := (min ((k : ℝ≥0∞) * g x) 1).toReal

def clip (g : V → ℝ≥0∞) (k : ℕ) (x : V) : ℝ := max (2 * capped g k x - 1) 0

theorem capped_eq (k : ℕ) (x : V) :
    ENNReal.ofReal (capped g k x) = min ((k : ℝ≥0∞) * g x) 1 :=
  ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne

theorem clip_jump (k n : ℕ) (w : ℕ → V) :
    jump (clip g k) n w ≤ 4 * jump (capped g k) n w := by
  have h (a b : ℝ) :
      (max (2*a-1) 0 - max (2*b-1) 0) ^ 2 ≤ 4 * (a-b)^2 := by
    rw [← sq_abs,show (4:ℝ) = 2^2 by norm_num,← sq_abs (a-b),← mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    have ha := le_abs_self (a-b)
    have hb := neg_le_abs (a-b)
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  exact (ENNReal.ofReal_le_ofReal (h ..)).trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]; rfl)

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  {P : Kernel V V} [IsMarkovKernel P] {o : V}

theorem Fades.capped_excessive (h : Fades P o g) (k : ℕ) : Excessive P (capped g k) := by
  refine ⟨fun x ↦ ⟨ENNReal.toReal_nonneg,ENNReal.ofReal_le_one.mp
    ((capped_eq ..).trans_le (min_le_right _ _))⟩,fun x ↦ ?_⟩
  simp_rw [capped_eq]
  apply le_min
  · refine le_trans ?_ (mul_le_mul_right (h.excess x) (k : ℝ≥0∞))
    rw [← lintegral_const_mul _ (measurable_of_countable g)]
    exact lintegral_mono fun _ ↦ min_le_left _ _
  · exact (lintegral_mono (g := fun _ ↦ 1) (fun _ ↦ min_le_right _ _)).trans (by simp)

omit [MeasurableSingletonClass V] [Countable V] in
theorem Fades.large (h : Fades P o g) (x : V) : ∀ᶠ k in atTop, clip g k x = 1 := by
  have hp := ENNReal.toReal_pos (h.pos x).ne' ((h.bounded x).trans_lt ENNReal.one_lt_top).ne
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (1 / (g x).toReal))] with k hk
  have hh : 1 ≤ (k : ℝ≥0∞) * g x := by
    apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.mul_ne_top (by simp) ((h.bounded x).trans_lt ENNReal.one_lt_top).ne)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_one,ENNReal.toReal_natCast]
    exact (div_le_iff₀ hp).mp hk
  norm_num [clip,capped,min_eq_right hh]

theorem Fades.small (h : Fades P o g) (k : ℕ) :
    ∀ᵐ w ∂law P o, ∀ᶠ n in atTop, clip g k (w n) = 0 := by
  filter_upwards [h.eventually_small (2*k) (by finiteness)] with w hw
  filter_upwards [hw] with n hn
  have ht : (2:ℝ≥0∞) * ENNReal.ofReal (capped g k (w n)) ≤ 1 := by
    rw [capped_eq]
    exact (mul_le_mul_right (min_le_left _ _) _).trans (by rw [← mul_assoc]; exact hn.le)
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_le_one] at ht
  exact max_eq_right (sub_nonpos.mpr ht)

end BRW.Merged.WalkTrace
