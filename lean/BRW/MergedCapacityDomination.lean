module

public import BRW.MergedCapacityStep
public import BRW.MergedCapacityPotential
import all BRW.OrdinaryPoint

@[expose] public section

/-! First moment bounds for the hitting probability and its one-step average.
Green convolution is finite for every finite target, including the empty set. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Capacity
open BRW.Ord
open private hit_upper green_split from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d] (Q : Finset (Site d)) (p : CriticalOffspring)

theorem hit_le (x : Site d) : hitE Q p x ≤ ∑ y ∈ Q, srwGreen x y := by
  rw [hitE,union_visits]
  exact (measure_biUnion_finset_le Q _).trans (sum_le_sum fun y _ ↦ hit_upper p x y)

theorem one_le (x : Site d) : one (hitE Q p) x ≤ ∑ y ∈ Q, srwGreen x y := by
  calc
    _ ≤ ∑' z, srwStep x z * ∑ y ∈ Q, srwGreen z y :=
      ENNReal.tsum_le_tsum fun z ↦ mul_le_mul_right (hit_le Q p z) _
    _ ≤ _ := by
      simp_rw [mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      refine sum_le_sum fun y _ ↦ ?_
      rw [green_split x y]
      exact le_add_self

def avg (x : Site d) := (one (hitE Q p) x).toReal

theorem avg_le (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, avg Q p x ≤ C * g 0 x := by
  choose K hK h using fixed_bound hd
  have hk : 0 ≤ ∑ y ∈ Q, K y := sum_nonneg fun y _ ↦ (hK y).le
  refine ⟨1 + ∑ y ∈ Q, K y,by positivity,fun x ↦ ?_⟩
  have hu := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun y _ ↦ g_finite hd x y))
    (one_le Q p x)
  rw [ENNReal.toReal_sum (fun y _ ↦ g_finite hd x y)] at hu
  rw [g_symm 0 x,add_mul,one_mul,sum_mul]
  exact hu.trans ((sum_le_sum fun y _ ↦ h y x).trans (le_add_of_nonneg_left (g_nonneg ..)))

def potentialE (H : Site d → ℝ≥0∞) (z : Site d) := ∑' x, srwGreen z x * H x

theorem potential_finite (hd : 5 ≤ d) (z : Site d) : potentialE (hitE Q p) z ≠ ∞ := by
  obtain ⟨C,_,h⟩ := green_convolution hd
  apply ne_of_lt
  calc
    _ ≤ ∑' x, srwGreen z x * ∑ y ∈ Q, srwGreen x y :=
      ENNReal.tsum_le_tsum fun x ↦ mul_le_mul_right (hit_le Q p x) _
    _ < ∞ := by
      simp_rw [mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      exact ENNReal.sum_lt_top.mpr fun y _ ↦ (h z y).2.1.trans_lt ENNReal.ofReal_lt_top

end BRW.Merged.Capacity
