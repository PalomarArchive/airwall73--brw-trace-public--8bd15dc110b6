module

public import BRW.MergedLowRows
import all BRW.OrdinaryPoint

@[expose] public section

/-! The finite-time second moment bound. The coefficient attached
to walk time i sums the possible lengths back to the common ancestor. -/

noncomputable section
open LatticeProb hiding step
open Finset MeasureTheory
open scoped ENNReal

namespace BRW.Merged.Low
open BRW.Ord
open BRW.Ord (moment rootVisit step cost truncVisits)
open private moment_succ step_mono from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

def factor := (1+p.variance)*2

omit [NeZero d] in
theorem cost_le (x y : Site d) (a : ℝ≥0∞) :
    cost p x y a ≤ (1+p.variance) * (rootVisit x y + a)^2 := by
  have hr : rootVisit x y ^ 2 = rootVisit x y := by unfold rootVisit; split <;> simp
  rw [cost,add_mul,one_mul]
  refine add_le_add ?_ (mul_le_mul_right (pow_le_pow_left' le_add_self 2) _)
  rw [add_sq,hr]
  exact le_self_add

theorem cost_window {b : ℕ → ℝ≥0∞} {N n : ℕ} (hn : n+1 ≤ N) (x y : Site d)
    (hb : ∀ i, srwMass i x y ≤ b i) :
    cost p x y (step (fun v ↦ moment p 1 n v y) x) ≤
      ∑ i ∈ range (n+1), srwMass i x y * (factor p * row b N i) := by
  simp_rw [first]
  refine (cost_le p x y _).trans ?_
  rw [← window_succ]
  refine (mul_le_mul_right (square_rows hb hn) _).trans_eq ?_
  rw [← mul_assoc,mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm ..

theorem triangular {b : ℕ → ℝ≥0∞} (hb : ∀ i, ∀ x y : Site d, srwMass i x y ≤ b i)
    {n N : ℕ} (hn : n ≤ N) (x y : Site d) :
    moment p 2 n x y ≤
      ∑ i ∈ range n, srwMass i x y * (factor p * cumulative b N (i+1)) := by
  induction n generalizing x with
  | zero => simp [moment,truncVisits,localTime]
  | succ n ih =>
    rw [moment_succ]
    refine (add_le_add (cost_window p hn x y (fun i ↦ hb i x y))
      (step_mono (g := fun z ↦ ∑ i ∈ range n, srwMass i z y *
        (factor p * cumulative b N (i+1))) (fun z ↦ ih (by omega) z) x)).trans_eq ?_
    rw [propagate,sum_range_succ',sum_range_succ' (n := n) (f := fun i ↦
      srwMass i x y * (factor p * cumulative b N (i+1))),add_right_comm,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add,← mul_add,cumulative,cumulative,sum_range_succ (n := i+1),add_comm (row ..)]
    · simp [cumulative]

theorem second {b : ℕ → ℝ≥0∞} (hb : ∀ i, ∀ x y : Site d, srwMass i x y ≤ b i)
    (n : ℕ) (x y : Site d) :
    moment p 2 n x y ≤ window n x y * (factor p * budget b n) := by
  refine (triangular p hb le_rfl x y).trans ?_
  rw [window,sum_mul]
  exact sum_le_sum fun i _ ↦ mul_le_mul_right (mul_le_mul_right (cumulative_le b n (i+1)) _) _

end BRW.Merged.Low
