module

public import BRW.MergedDeletion
import all BRW.RecurrenceWeightInduction

@[expose] public section

/-! Proper subsets consume at most one half of the weight. A single
unmarked factor per incidence cannot by itself describe all weights. -/

noncomputable section
open LatticeProb Finset
open scoped Classical ENNReal NNReal

namespace BRW.Merged.Ports
open Simplified.Dimer Colonies.DeletionExpansion
open BRW.Colonies.DeletionExpansion (coefficient)
open BRW.Colonies.DeletionExpansion (coefficient_spec)
open private proper_contribution from BRW.RecurrenceWeightInduction

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) {k : ℕ}

theorem constant_pos : 0 < constant p d k := by
  have h := ENNReal.toNNReal_pos (Cut.leaf_probability_pos p).ne' (p.μ.apply_lt_top 0).ne
  exact (inv_pos.mpr h).trans_le (le_max_left _ _)

theorem half (hk : 2 ≤ k) (hp : 0 < p.μ k) {ε : ℝ≥0}
    (he : ε < (2 * constant p d k)⁻¹) {a : Site d} (port : ℕ → Port a) :
    ∃ B : Finset ℕ → ℝ≥0, ∀ I : Finset ℕ, 0 < B I ∧
      w p port I = ∑ J ∈ I.powerset, B J * ε ^ (I.card - J.card) ∧
      (∑ J ∈ I.ssubsets, B J * ε ^ (I.card - J.card)) ≤ w p port I / 2 := by
  let C := constant p d k
  let B := coefficient ε (w p port)
  have hC : 0 < C := constant_pos p
  have h : ε * C < 1/2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2),mul_assoc,mul_comm C]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ≥0) < 2*C)).mp (by rw [one_div]; exact he)
  have hm := coefficient_spec ε (w p port) (h.trans (by norm_num : (1 : ℝ≥0)/2 < 1))
    (weight_pos p hk hp port) (deletion p hk hp port)
  refine ⟨B,fun I ↦ ⟨(hm I).1,(hm I).2.trans ?_,?_⟩⟩
  · exact sum_congr rfl fun J hJ ↦ by rw [card_sdiff_of_subset (mem_powerset.mp hJ)]
  calc
    _ = ∑ J ∈ I.ssubsets, B J * ε ^ (I \ J).card :=
      sum_congr rfl fun J hJ ↦ by rw [card_sdiff_of_subset (mem_ssubsets.mp hJ).subset]
    _ ≤ ε * ∑ i ∈ I, w p port (I.erase i) := (proper_contribution ε I B).trans_eq
      (congrArg (ε * ·) (sum_congr rfl fun i _ ↦ (hm (I.erase i)).2.symm))
    _ ≤ ε * (C * w p port I) := mul_le_mul_right (deletion p hk hp port I) _
    _ ≤ (1/2) * w p port I := by rw [← mul_assoc]; exact mul_le_mul_left h.le _
    _ = w p port I / 2 := by ring

theorem no_geometric_weight {a : Site d} (port : ℕ → Port a)
    {c ε : ℝ≥0} (hc : 0 < c) (he : 0 < ε) :
    ¬ ∀ I : Finset ℕ, w p port I = c * ε ^ I.card := by
  intro hw
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  let C := constant p d k
  obtain ⟨n,hn⟩ := exists_nat_gt (C*ε)
  have hs := deletion p hk hp port (range (n+1))
  have hv (i : ℕ) (hi : i ∈ range (n+1)) :
      w p port ((range (n+1)).erase i) = c * ε ^ n := by
    rw [hw,card_erase_of_mem hi,card_range,Nat.add_sub_cancel]
  rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,hw,card_range,pow_succ] at hs
  have hh : (((n+1:ℕ):ℝ≥0)) ≤ C*ε := by
    apply le_of_mul_le_mul_right _ (show 0 < c * ε^n by positivity)
    exact hs.trans_eq (by unfold C; ring)
  exact hn.not_ge ((Nat.cast_le.mpr (Nat.le_succ _)).trans hh)

end BRW.Merged.Ports
