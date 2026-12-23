module

public import BRW.MergedCapacityRatio
public import BRW.MergedCapacityConvolution
public import BRW.MergedMovingSum

@[expose] public section

/-! A signed charge decaying at least as fast as the square of the Green
function has a summable potential, with the expected ratio at infinity. -/

noncomputable section
open LatticeProb Filter
open scoped Topology

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d]

def Decay (q : Site d → ℝ) := ∃ A : ℝ, 0 < A ∧ ∀ x, |q x| ≤ A * g 0 x ^ 2

theorem summable_charge (hd : 5 ≤ d) {q : Site d → ℝ} (hq : Decay q) : Summable q := by
  obtain ⟨A,hA,h⟩ := hq
  exact Summable.of_norm_bounded ((g_square hd 0).mul_left A) fun x ↦ by
    rw [Real.norm_eq_abs]
    exact h x

theorem summable_potential (hd : 5 ≤ d) {q : Site d → ℝ} (hq : Decay q) (z : Site d) :
    Summable fun x ↦ g z x * q x := by
  obtain ⟨c,C,hc,hC,h⟩ := g_compare (d := d) hd
  refine Summable.of_norm_bounded ((summable_charge hd hq).norm.mul_left C) fun x ↦ ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (g_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right ((h z x).2.trans (div_le_self hC.le
    (one_le_pow₀ (le_add_of_nonneg_right dist_nonneg)))) (norm_nonneg _)

theorem ratio_bound {z x : Site d} {A B t : ℝ} (hd : 5 ≤ d)
    (hA : 0 < A) (hB : 0 < B) (ht : |t| ≤ A * g 0 x ^ 2)
    (hg : g z x * g x 0 ≤ B * g z 0 * (g z x + g 0 x)) :
    ‖g z x * t / g z 0 - t‖ ≤
      A*(B+1)*g 0 x^2 + A*B*(g z x * g 0 x) := by
  have hx := g_pos hd (0 : Site d) x
  have hz := g_pos hd z 0
  have hzx := g_pos hd z x
  rw [g_symm x 0] at hg
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos hzx,abs_of_pos hz]
  refine (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hzx.le)
    hz.le) ht).trans ?_
  rw [div_add',div_le_iff₀ hz]
  · nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ A*g 0 x by positivity)]
  · exact hz.ne'

theorem potential_limit (hd : 5 ≤ d) {q : Site d → ℝ} (hq : Decay q) :
    Tendsto (fun z ↦ (∑' x, g z x * q x) / g z 0) (far d) (𝓝 (∑' x, q x)) := by
  obtain ⟨A,hA,ha⟩ := hq
  obtain ⟨B,hB,hb⟩ := three (d := d) hd
  obtain ⟨C,_,hc⟩ := g_convolution (d := d) hd
  let f (z x : Site d) := g z x * q x / g z 0 - q x
  have hs (z : Site d) : Summable (f z) :=
    ((summable_potential hd ⟨A,hA,ha⟩ z).div_const _).sub (summable_charge hd ⟨A,hA,ha⟩)
  have ht : Tendsto (fun z ↦ ∑' x, ‖f z x‖) (far d) (𝓝 0) := by
    refine moving_sum (b := fun x ↦ A*(B+1)*g 0 x^2)
      (c := fun z x ↦ A*B*(g z x*g 0 x)) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
      (fun z x ↦ mul_nonneg (by positivity) (mul_nonneg (g_nonneg _ _) (g_nonneg _ _)))
      (fun z x ↦ ratio_bound hd hA hB (ha x) (hb z 0 x)) ((g_square hd 0).mul_left _)
      (fun z ↦ (hc z 0).1.mul_left _) (fun x ↦ ?_) ?_
    · simpa only [f,mul_div_right_comm,one_mul,sub_self,norm_zero] using
        (((ratio hd x).mul_const (q x)).sub_const (q x)).norm
    · simp_rw [tsum_mul_left]
      simpa only [mul_zero] using (vanishing (d := d) hd).const_mul (A*B)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) ht
  have he := norm_tsum_le_tsum_norm (hs z).norm
  unfold f at he
  rw [(((summable_potential hd ⟨A,hA,ha⟩ z).div_const _).tsum_sub
    (summable_charge hd ⟨A,hA,ha⟩)),tsum_div_const] at he
  exact he

end BRW.Merged.Capacity
