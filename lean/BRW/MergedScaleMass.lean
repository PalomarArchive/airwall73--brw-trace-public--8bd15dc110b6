module

public import BRW.MergedDisplacementLaw
public import BRW.MergedParity
public import BRW.OrdinaryStopping
import all BRW.OrdinaryStopping

@[expose] public section

/-! Uniform two-sided estimates for a short displacement on the scale of
the cut. The lower bound uses one site of the correct parity. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Scale
open private step_dist from BRW.OrdinaryStopping
variable {d : ℕ} [NeZero d]

def factor (d n : ℕ) := ENNReal.ofReal ((n : ℝ)^(-((d : ℝ)/2)))

private theorem near_point {m : ℕ} (hm : 1 ≤ m) :
    ∃ u ∈ shortOffsets d, dist 0 u ≤ Real.sqrt m ∧
      (graphNorm (0-u) : ZMod 2) = (m : ZMod 2) := by
  obtain h|h := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) m
  · exact ⟨0,(mem_short _).mpr (by simp),by simp [h]⟩
  have hu : graphNorm (unit (0 : Fin d)) = 1 := by
    unfold graphNorm
    rw [sum_eq_single 0]
    · simp [unit]
    · intro j _ h
      simp [unit,Pi.single_eq_of_ne h]
    · simp
  refine ⟨unit 0,(mem_short _).mpr (by rw [hu]; decide),?_,?_⟩
  · have hd : dist (0 : Site d) (unit 0) ≤ 1 := by
      simpa only [zero_add,dirVec_eq_unit] using step_dist (0 : Site d) (0,true)
    exact hd.trans (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm))
  · rw [zero_sub,graphNorm_neg,hu,Nat.cast_one,h]

theorem mass_lower :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
      n ≤ m → m ≤ 5*n → c * factor d n ≤ shortMass d m := by
  obtain ⟨c,hc,N,h⟩ := gaussian_lower (d := d)
  let t := -((d : ℝ) / 2)
  have ht : t ≤ 0 := by unfold t; exact neg_nonpos.mpr (by positivity)
  refine ⟨ENNReal.ofReal (c * (5 : ℝ)^t),ENNReal.ofReal_pos.mpr (by positivity),N+1,
    fun n hn m hm hu ↦ ?_⟩
  obtain ⟨u,hu',hd,hp⟩ := near_point (d := d) (m := m) (by omega)
  refine le_trans ?_ (single_le_sum (f := fun x ↦ srwMass m (0 : Site d) x)
    (fun _ _ ↦ bot_le) hu')
  refine le_trans ?_ (h m (by omega) _ u hd hp)
  rw [factor,← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hu) ht) hc.le

theorem mass_upper :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m →
      shortMass d m ≤ C * factor d n := by
  obtain ⟨c,C,hc,hC,h⟩ := gaussian_upper (d := d)
  refine ⟨(shortOffsets d).card * ENNReal.ofReal C,ENNReal.mul_lt_top (by simp)
    ENNReal.ofReal_lt_top,fun n hn m hm ↦ ?_⟩
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := hn0.trans_le hmn
  calc
    _ ≤ ∑ _u ∈ shortOffsets d, ENNReal.ofReal C * factor d n := by
      refine sum_le_sum fun u _ ↦ (h m (hn.trans hm) 0 u).trans ?_
      rw [factor,← ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(c * dist 0 u ^ 2) / m) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) hm0.le)
      refine (mul_le_of_le_one_right (by positivity) he).trans ?_
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hm0.le,
        show 1 / (2 : ℝ) * d = d/2 by ring,div_eq_mul_inv,← Real.rpow_neg hm0.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 hmn (neg_nonpos.mpr (by positivity))) hC.le
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end BRW.Merged.Scale
