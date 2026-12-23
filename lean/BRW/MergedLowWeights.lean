module

public import BRW.MergedLowBudget

@[expose] public section

/-! Divergence after paying the harmonic loss. Each partial sum of
the original harmonic series bounds the denominators up to that time. -/

noncomputable section
open Finset Filter
open scoped Topology

namespace BRW.Merged.Low

theorem H_mono : Monotone H := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ ↦ by positivity

theorem H_scale (K n : ℕ) (hK : 1 ≤ K) : H (K*n) ≤ K * H n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have he : H (n+1) = H n + 1/(n+1:ℝ) := sum_range_succ _ _
    have ht : H (K*n+K) = H (K*n) +
        ∑ j ∈ range K, 1/(((K*n+j:ℕ):ℝ)+1) := sum_range_add _ _ _
    rw [Nat.mul_succ,he,ht,mul_add]
    refine add_le_add ih ?_
    calc
      _ ≤ ∑ _j ∈ range K, 1/(n+1:ℝ) := by
        refine sum_le_sum fun j _ ↦ one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast Nat.add_le_add_right ((Nat.le_mul_of_pos_left n hK).trans (Nat.le_add_right _ j)) 1
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

def weight (i : ℕ) := 1 / ((i+1:ℝ) * H (i+1))

theorem weight_pos (i : ℕ) : 0 < weight i := by
  have h := H_pos (Nat.succ_pos i)
  unfold weight
  positivity

theorem weights_diverge : ¬ Summable weight := by
  intro hs
  obtain ⟨N,hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds
    (show (∑' i, weight i) - 1/2 < ∑' i, weight i by linarith))).exists
  change (∑' i, weight i) - 1/2 < ∑ i ∈ range N, weight i at hN
  have hh : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop (N+1)).and
    (hh.eventually (eventually_gt_atTop (2*H N)))).exists
  have hnm : N ≤ m := by omega
  have hw := hs.sum_le_tsum (range m) (fun i _ ↦ (weight_pos i).le)
  rw [← sum_range_add_sum_Ico _ hnm] at hw
  have hw' : (∑ i ∈ Ico N m, weight i) ≤ 1/2 := by linarith
  have hM := H_pos (show 0 < m by omega)
  have hb : H m ≤ H N + 1/2 * H m := by
    conv_lhs => rw [H,← sum_range_add_sum_Ico _ hnm]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right hw' hM.le))
    rw [sum_mul]
    refine sum_le_sum fun i hi ↦ ?_
    have he : 1/(i+1:ℝ) = weight i * H (i+1) := by
      have hi' := H_pos (Nat.succ_pos i)
      unfold weight
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (H_mono (mem_Ico.mp hi).2) (weight_pos i).le
  linarith

theorem partial_diverge : Tendsto (fun n ↦ ∑ i ∈ range n, weight i) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i ↦ (weight_pos i).le).mp weights_diverge

end BRW.Merged.Low
