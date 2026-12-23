module

public import BRW.MergedGreen
public import LatticeProb.Walk.LocalLimitTheorem.PairedLocalCLT

@[expose] public section

/-! The parity-qualified local lower bound used in the discussion of (3.1).
The paired local central limit theorem is from the pinned Lean package. -/

noncomputable section
open LatticeProb LatticeProb.ContinuousTime
open scoped ENNReal

namespace BRW.Merged

theorem gaussian_lower {d : ℕ} [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y : Site d,
      dist x y ≤ Real.sqrt n → (graphNorm (x-y) : ZMod 2) = (n : ZMod 2) →
        ENNReal.ofReal (c * (n : ℝ)^(-((d : ℝ)/2))) ≤ srwMass n x y := by
  have hd : 1 ≤ d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, hC, h⟩ := LocalCLT.exists_abs_srwHeat_sub_le hd
  let A := (2 * Real.pi / d) ^ (-(d : ℝ) / 2)
  let c := A * Real.exp (-((d : ℝ) * d / 2))
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (C / c)
  refine ⟨c, hc, M + 1, fun n hn x y hxy hp ↦ ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hsq : euclidNorm (x-y) ^ 2 ≤ d * (n : ℝ) := by
    rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
    calc
      _ ≤ ∑ _i : Fin d, (n : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hi := (dist_le_pi_dist x y i).trans hxy
        rw [Int.dist_eq',Int.cast_abs] at hi
        rw [Pi.sub_apply, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq (Real.sq_sqrt hn0.le)
      _ = _ := by simp
  let f := (n : ℝ)^(-((d : ℝ)/2))
  have hf : 0 < f := by unfold f; positivity
  have hg : c * f ≤ ctGauss d n (x-y) := by
    rw [ctGauss_eq hd hn0]
    change A * _ * f ≤ A * (f * _)
    rw [mul_right_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply mul_le_mul_of_nonneg_left _ hf.le
    rw [Real.exp_le_exp, le_div_iff₀ hn0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hd0.le]
  have herr : C * (n : ℝ) ^ (-((d : ℝ) + 2) / 2) ≤ c * f := by
    have hc' : C / n ≤ c := (div_le_iff₀ hn0).mpr (by
      have := (div_le_iff₀ hc).mp (hM.le.trans hm)
      linarith)
    rw [show -((d : ℝ) + 2) / 2 = -(d / (2 : ℝ)) - 1 by ring,
      Real.rpow_sub hn0, Real.rpow_one, mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left hc' hf.le |>.trans_eq (mul_comm f c)
  rw [srwMass_eq_srwHeat]
  apply ENNReal.ofReal_le_ofReal
  have hr := (abs_le.mp ((h n (by omega) (x-y) hp).trans herr)).1
  change c * f ≤ _
  linarith

end BRW.Merged
