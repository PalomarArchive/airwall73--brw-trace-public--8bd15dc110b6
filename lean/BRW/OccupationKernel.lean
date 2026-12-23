module

public import LatticeProb.Walk.Infinite

@[expose] public section

/-! Simple random walk kernels in the extended nonnegative reals.
All sums retain their meaning in recurrent dimensions. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory
open scoped ENNReal

variable {d : ℕ} [NeZero d]

/-- The one-step transition probability of the lattice walk. -/
def srwStep (y v : Site d) : ℝ≥0∞ :=
  stepLaw d {a | y + dirVec a = v}

/-- The mass at time `n`, started from `y`. -/
def srwMass : ℕ → Site d → Site d → ℝ≥0∞
  | 0, y, v => if y = v then 1 else 0
  | n + 1, y, v => ∑' z, srwMass n y z * srwStep z v

/-- The unrestricted Green function, including time zero. -/
def srwGreen (y v : Site d) : ℝ≥0∞ := ∑' n : ℕ, srwMass n y v

/-- The Green convolution with one intervening spatial step, as in Lemma 2.1. -/
def srwGPG (y v : Site d) : ℝ≥0∞ :=
  ∑' b : Site d, (∑' a : Site d, srwGreen y a * srwStep a b) * srwGreen b v

/-- Chapman–Kolmogorov for the finite-time transition masses. -/
theorem srwMass_add (i j : ℕ) (y v : Site d) :
    (∑' a : Site d, srwMass i y a * srwMass j a v) = srwMass (i + j) y v := by
  induction j generalizing v with
  | zero => simp [srwMass, mul_ite]
  | succ j ih =>
    simp only [srwMass, ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, ih]
    rfl

private theorem green_step (y b : Site d) :
    (∑' a : Site d, srwGreen y a * srwStep a b) = ∑' n : ℕ, srwMass (n+1) y b := by
  simp only [srwGreen, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

private theorem count_time_splits (f : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, ∑' j : ℕ, f (i + 1 + j)) = ∑' n : ℕ, (n : ℝ≥0∞) * f n := by
  let g (q : ℕ × ℕ) := f (q.1 + 1 + q.2)
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  calc
    _ = ∑' q : ℕ × ℕ, g q := ENNReal.tsum_prod'.symm
    _ = ∑' q : (n : ℕ) × ↥(Finset.HasAntidiagonal.antidiagonal n), g (e q) := (e.tsum_eq g).symm
    _ = ∑' n : ℕ, ∑' q : ↥(Finset.HasAntidiagonal.antidiagonal n), g (e ⟨n, q⟩) := ENNReal.tsum_sigma' _
    _ = ∑' n : ℕ, ((n+1 : ℕ) : ℝ≥0∞) * f (n+1) := by
      congr 1
      funext n
      have hterm (q : ↥(Finset.HasAntidiagonal.antidiagonal n)) : g (e ⟨n, q⟩) = f (n+1) := by
        change f (q.val.1 + 1 + q.val.2) = _
        have hq := Finset.HasAntidiagonal.mem_antidiagonal.mp q.property
        congr 1
        omega
      simp [hterm, tsum_fintype, nsmul_eq_mul]
    _ = _ := by
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
      simp

/-- Counting the possible times for the distinguished intervening step yields
the time-weighted heat kernel. This is valid even when both sides are infinite. -/
theorem srwGPG_eq_time_sum (y v : Site d) :
    srwGPG y v = ∑' n : ℕ, (n : ℝ≥0∞) * srwMass n y v := by
  unfold srwGPG
  simp_rw [green_step]
  simp only [srwGreen, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [← ENNReal.tsum_mul_left]
  calc
    _ = ∑' i : ℕ, ∑' j : ℕ, ∑' b : Site d, srwMass (i+1) y b * srwMass j b v := by
      exact tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := by simpa only [srwMass_add] using count_time_splits (fun n => srwMass n y v)

end BRW
