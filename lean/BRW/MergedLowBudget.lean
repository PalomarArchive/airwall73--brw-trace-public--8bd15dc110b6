module

public import BRW.MergedLowRows
public import BRW.MergedHeatGaussian

@[expose] public section

/-! In dimension four the time-weighted heat kernel costs only
a harmonic sum. The same estimate with a power covers dimensions one to three. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal

namespace BRW.Merged.Low
variable {d : ℕ} [NeZero d]

def H (n : ℕ) := ∑ i ∈ range n, 1 / (i + 1 : ℝ)

theorem H_pos {n : ℕ} (hn : 0 < n) : 0 < H n :=
  sum_pos (fun i _ ↦ by positivity) (nonempty_range_iff.mpr hn.ne')

theorem majorant :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ x y : Site d,
      srwMass i x y ≤ ENNReal.ofReal (K / Real.sqrt (i+1) ^ d) := by
  obtain ⟨K,hK,h⟩ := Heat.half_point (d := d)
  refine ⟨K,by linarith,fun i x y ↦ ?_⟩
  by_cases hi : i = 0
  · subst i
    simp only [srwMass,Nat.cast_zero,zero_add,Real.sqrt_one,one_pow,div_one]
    split
    · exact ENNReal.one_le_ofReal.mpr hK
    · exact bot_le
  simpa only [Nat.cast_add,Nat.cast_one] using h (i+1) i (by omega) (by omega) (by omega) x y

omit [NeZero d] in
theorem weight_identity (hd : d ≤ 4) (K t : ℝ) (ht : 0 < t) :
    t * (K / Real.sqrt t ^ d) = K * Real.sqrt t ^ (4-d) / t := by
  have he : Real.sqrt t ^ (4-d) * Real.sqrt t ^ d = t^2 := by
    rw [← pow_add,Nat.sub_add_cancel hd,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]
  field_simp
  nlinarith only [congrArg (K * ·) he]

theorem uniform_budget (hd : d ≤ 4) :
    ∃ (b : ℕ → ℝ≥0∞) (B : ℝ), 0 < B ∧
      (∀ i, ∀ x y : Site d, srwMass i x y ≤ b i) ∧
      ∀ m : ℕ, 1 ≤ m → budget b (2*m+1) ≤
        ENNReal.ofReal (B * Real.sqrt m ^ (4-d) * H (2*m+1)) := by
  obtain ⟨K,hK,h⟩ := majorant (d := d)
  refine ⟨_,K*2^(4-d),by positivity,h,fun m hm ↦ ?_⟩
  rw [budget,H,mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hi₀ : 0 < (i:ℝ) + 1 := by positivity
  have hs : Real.sqrt (i+1) ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    norm_num
    exact_mod_cast (show i+1 ≤ 4*m by omega)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,← ENNReal.ofReal_add
    (by positivity) (by positivity),← ENNReal.ofReal_mul hi₀.le,weight_identity hd _ _ hi₀]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div, mul_assoc K,← mul_pow]
  gcongr

end BRW.Merged.Low
