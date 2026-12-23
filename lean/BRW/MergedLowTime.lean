module

public import BRW.OrdinaryPoint
import all BRW.OrdinaryPoint

@[expose] public section

/-! Finite generation windows for ordinary branching walks, including
dimensions in which the full Green function can be infinite. -/

noncomputable section
open LatticeProb hiding step
open Finset MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Low
open BRW.Ord
open BRW.Ord (truncVisits arrival rootVisit moment step childSample)
open private arrival_moment trunc_succ lintegral_childSum measurable_arrival from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d]

def window (n : ℕ) (x y : Site d) := ∑ i ∈ range n, srwMass i x y

theorem walk_succ (i : ℕ) (x y : Site d) :
    (∑' z, srwStep x z * srwMass i z y) = srwMass (i+1) x y := by
  have h (z : Site d) : srwStep x z = srwMass 1 x z := by simp [srwMass,ite_mul]
  simp_rw [h,srwMass_add,Nat.one_add]

theorem propagate (a : ℕ → ℝ≥0∞) (n : ℕ) (x y : Site d) :
    step (fun z ↦ ∑ i ∈ range n, srwMass i z y * a i) x =
      ∑ i ∈ range n, srwMass (i+1) x y * a i := by
  unfold step
  simp_rw [mul_sum,← mul_assoc]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  simp_rw [ENNReal.tsum_mul_right,walk_succ]

theorem window_succ (n : ℕ) (x y : Site d) :
    window (n+1) x y = rootVisit x y + step (fun z ↦ window n z y) x := by
  have h := propagate (fun _ ↦ 1) n x y
  simp only [mul_one] at h
  rw [window,sum_range_succ',add_comm,srwMass]
  exact congrArg ((if x = y then 1 else 0) + ·) h.symm

theorem first (p : CriticalOffspring) (n : ℕ) (x y : Site d) :
    moment p 1 n x y = window n x y := by
  induction n generalizing x with
  | zero => simp [moment,truncVisits,localTime,window]
  | succ n ih =>
    have h := arrival_moment p n 1 x y
    simp_rw [ih,pow_one] at h
    rw [window_succ,← h]
    unfold moment
    simp_rw [pow_one,trunc_succ]
    rw [lintegral_add_left (f := fun _ : Sample d ↦ rootVisit x y) measurable_const,
      lintegral_const,measure_univ,mul_one,lintegral_childSum _ _ (measurable_arrival n x y)]

end BRW.Merged.Low
