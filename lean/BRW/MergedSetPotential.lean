module

public import BRW.MergedSetVisits
public import BRW.MergedGreen
public import BRW.CubeSum
import all BRW.OrdinaryPoint

@[expose] public section

/-! The Green potential of all the sites of one cube. The bound
on its convolution costs four powers of the radius in every d ≥ 5. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Region
open BRW.Ord
open private green_compare green_symm from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d]

def convolution (Q : Finset (Site d)) (x : Site d) :=
  ∑' u, srwGreen x u * g Q u

theorem convolution_bound (hd : 5 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (y z : Site d) (r : ℝ), 1 ≤ r →
      convolution (latticeCube z r) y ≤ ENNReal.ofReal (A * r ^ 4) := by
  obtain ⟨C,hC,h⟩ := green_convolution hd
  obtain ⟨K,hK,hq⟩ := exists_cubeSum_decay_le d hd
  refine ⟨C*K,by positivity,fun y z r hr ↦ ?_⟩
  unfold convolution g
  simp_rw [mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  have hd' : 4 - (d : ℝ) = -((d-4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ d)]
    norm_num
  calc
    _ ≤ ∑ v ∈ latticeCube z r, ENNReal.ofReal (C * (1+dist y v)^(4-(d : ℝ))) := by
      apply sum_le_sum
      intro v _
      rw [hd',Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
      exact (h y v).2.1
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),← mul_sum,mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hq y z r hr) hC.le)

theorem three_green (hd : 5 ≤ d) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ x y u : Site d,
      srwGreen x u * srwGreen u y ≤ C * srwGreen x y * (srwGreen x u + srwGreen y u) := by
  obtain ⟨B,hB,h⟩ := green_compare (d := d) hd
  let C := 1 + B
  have hc : B ≤ C := le_add_self
  refine ⟨C,zero_lt_one.trans_le le_self_add,
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,lt_top_iff_ne_top.mpr hB⟩,fun x y u ↦ ?_⟩
  rcases h x y u with h'|h'
  · refine mul_le_mul' (h'.trans (mul_le_mul_left hc _)) ?_
    rw [green_symm u y]
    exact le_add_self
  · rw [mul_comm (srwGreen x u)]
    exact mul_le_mul' (h'.trans (mul_le_mul_left hc _)) le_self_add

theorem quadratic_bound (hd : 5 ≤ d) :
    ∃ B : ℝ≥0∞, 0 < B ∧ B < ∞ ∧ ∀ (z x : Site d) (r : ℝ), 1 ≤ r →
      let Q := latticeCube z r
      (∑' u, srwGreen x u * (g Q u)^2) ≤ B * ENNReal.ofReal (r^4) * g Q x := by
  obtain ⟨C,hC,hC',h⟩ := three_green (d := d) hd
  obtain ⟨A,hA,hq⟩ := convolution_bound (d := d) hd
  have ha := ENNReal.ofReal_pos.mpr hA
  refine ⟨C * (ENNReal.ofReal A + ENNReal.ofReal A),by positivity,
    ENNReal.mul_lt_top hC' (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩),fun z x r hr ↦ ?_⟩
  let Q := latticeCube z r
  let F := fun y u ↦ srwGreen x u * srwGreen u y * g Q u
  have hs (u : Site d) : srwGreen x u * (g Q u)^2 = ∑ y ∈ Q, F y u := by
    rw [sq,← mul_assoc]
    simp only [F,← sum_mul,← mul_sum,g]
  change (∑' u, srwGreen x u * (g Q u)^2) ≤ _ * g Q x
  rw [tsum_congr hs]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable),
    show g Q x = ∑ y ∈ Q, srwGreen x y from rfl,mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  calc
    ∑' u, F y u ≤ ∑' u, C * srwGreen x y *
        (srwGreen x u * g Q u + srwGreen y u * g Q u) :=
      ENNReal.tsum_le_tsum fun u ↦ by
        rw [← add_mul,← mul_assoc]
        exact mul_le_mul_left (h x y u) _
    _ = C * srwGreen x y * (convolution Q x + convolution Q y) := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
      rfl
    _ ≤ C * srwGreen x y * (ENNReal.ofReal (A*r^4) + ENNReal.ofReal (A*r^4)) :=
      mul_le_mul_right (add_le_add (hq x z r hr) (hq y z r hr)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hA.le,← add_mul]
      ac_rfl

end BRW.Merged.Region
