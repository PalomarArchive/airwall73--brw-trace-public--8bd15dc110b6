module

public import BRW.MergedHeatLong
public import LatticeProb.Walk.LocalLimitTheorem.PairedLocalCLT

@[expose] public section

/-! One-dimensional point probabilities on every fixed diffusive scale.
Use the error estimate for the parity-qualified local limit theorem. -/

noncomputable section
open LatticeProb LatticeProb.ContinuousTime

namespace BRW.Merged.Heat

theorem diffusive {d : ℕ} [NeZero d] (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : Site d,
      euclidNorm x ^ 2 ≤ B * n → (graphNorm x : ZMod 2) = (n : ZMod 2) →
        c * (n : ℝ)^(-((d : ℝ)/2)) ≤ srwHeat d n x := by
  have hd : 1 ≤ d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, hC, h⟩ := LocalCLT.exists_abs_srwHeat_sub_le hd
  let A := (2 * Real.pi / d) ^ (-(d : ℝ) / 2)
  let c := A * Real.exp (-((d : ℝ) * B / 2))
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (C / c)
  refine ⟨c, hc, M + 1, fun n hn x hsq hp ↦ ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  let f := (n : ℝ)^(-((d : ℝ)/2))
  have hf : 0 < f := by unfold f; positivity
  have hg : c * f ≤ ctGauss d n x := by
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
  have hr := (abs_le.mp ((h n (by omega) x hp).trans herr)).1
  change c * f ≤ _
  linarith

theorem one_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ k : ℤ,
      (k : ℝ)^2 ≤ 2*d*m → (k.natAbs : ZMod 2) = (m : ZMod 2) →
        c / Real.sqrt m ≤ S1 m k := by
  obtain ⟨c,hc,N,h⟩ := diffusive (d := 1) (2*d)
  refine ⟨c,hc,N,fun m hm k hk hp ↦ ?_⟩
  have hs : euclidNorm (![k] : Site 1) ^ 2 ≤ 2*d*(m : ℝ) := by
    rw [euclidNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa using hk
  have h' := h m hm ![k] hs (by rwa [graphNorm_one])
  rw [← sqrt_power,pow_one,← div_eq_mul_inv] at h'
  exact h'

theorem one_upper (m : ℕ) (k : ℤ) :
    S1 m k ≤ Real.sqrt 2 / Real.sqrt ((m : ℝ) + 1) :=
  srwHeat_one_le m k

end BRW.Merged.Heat
