module

public import BRW.SimplifiedDimerEntrance

@[expose] public section

/-! The explicit constants in the deletion bound of §7.2.
All powers are for the sampled stopped-tree weights. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal NNReal

namespace BRW.Merged.Ports
open Simplified.Dimer
variable {d : ℕ} [NeZero d] (p : CriticalOffspring) {k : ℕ}

def w {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) := (weight p port I).toNNReal

def delta (d k : ℕ) := (insertionFactor p d k).toNNReal

def constant (d k : ℕ) := max (p.μ 0).toNNReal⁻¹ (2 / delta p d k)

theorem delta_finite (hk : 2 ≤ k) : insertionFactor p d k ≠ ⊤ := by
  rw [← insertion_mass p k hk false (fun _ ↦ (0,true) : List ℕ → Dir d)]
  exact measure_ne_top _ _

theorem delta_pos (hk : 2 ≤ k) (hp : 0 < p.μ k) : 0 < delta p d k := by
  have hz := Cut.leaf_probability_pos p
  have hd : 0 < ((2*(d:ℝ≥0∞))⁻¹) := ENNReal.inv_pos.mpr (by finiteness)
  exact ENNReal.toNNReal_pos (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne')
    (pow_ne_zero _ hz.ne')) (pow_ne_zero _ hd.ne')) (delta_finite p hk)

theorem fixed (hk : 2 ≤ k) {a : Site d} (port : ℕ → Port a)
    {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) :
    delta p d k * ∑ i ∈ I.erase j, w p port (I.erase i) ≤ w p port I := by
  have hi := entranceIndependent (d := d) p
  have h := rooted_deletion p port hj hk
  rw [← hi a port I j hj] at h
  have he (i : ℕ) (h' : i ∈ I.erase j) : weight p port (I.erase i) =
      rootedWeight p port (I.erase i) j :=
    hi a port _ j (mem_erase.mpr ⟨(mem_erase.mp h').1.symm,hj⟩)
  apply ENNReal.coe_le_coe.mp
  unfold delta w
  rw [ENNReal.coe_mul,ENNReal.coe_toNNReal (delta_finite p hk),ENNReal.ofNNReal_finsetSum]
  simp_rw [ENNReal.coe_toNNReal (weight_ne_top p port _)]
  rw [sum_congr rfl he]
  exact h

theorem deletion (hk : 2 ≤ k) (hp : 0 < p.μ k) {a : Site d} (port : ℕ → Port a)
    (I : Finset ℕ) : ∑ i ∈ I, w p port (I.erase i) ≤ constant p d k * w p port I := by
  rcases I.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp
  rcases (I.erase j).eq_empty_or_nonempty with he | ⟨l,hl⟩
  · have hI : I = {j} := by rw [← insert_erase hj,he]; rfl
    have hz : 0 < (p.μ 0).toNNReal :=
      ENNReal.toNNReal_pos (Cut.leaf_probability_pos p).ne' (p.μ.apply_lt_top 0).ne
    have hleaf : (p.μ 0).toNNReal ≤ w p port I := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_toNNReal (p.μ.apply_lt_top 0).ne,w,ENNReal.coe_toNNReal
        (weight_ne_top p port I),entranceIndependent p a port I j hj,hI]
      exact singleton_weight_lower p port j
    have hsum : (∑ i ∈ I, w p port (I.erase i)) = 1 := by simp [hI,w,weight]
    rw [hsum,← inv_mul_cancel₀ hz.ne']
    exact mul_le_mul (le_max_left _ _) hleaf zero_le zero_le
  · refine le_trans ?_ (mul_le_mul_left (le_max_right _ _) (w p port I))
    rw [div_mul_eq_mul_div,le_div_iff₀ (delta_pos p hk hp),mul_comm,← I.add_sum_erase
      (fun i ↦ w p port (I.erase i)) hj,mul_add,two_mul]
    have hs := single_le_sum (s := I.erase l) (f := fun i ↦ w p port (I.erase i))
      (fun _ _ ↦ zero_le) (mem_erase.mpr ⟨(mem_erase.mp hl).1.symm,hj⟩)
    exact add_le_add ((mul_le_mul_right hs _).trans
      (fixed p hk port (mem_of_mem_erase hl))) (fixed p hk port hj)

theorem weight_pos (hk : 2 ≤ k) (hp : 0 < p.μ k) {a : Site d} (port : ℕ → Port a)
    (I : Finset ℕ) : 0 < w p port I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [w,weight]
    have h := (ih (I.erase i) (erase_ssubset hi)).trans_le
      ((single_le_sum (f := fun j ↦ w p port (I.erase j)) (fun _ _ ↦ zero_le) hi).trans
        (deletion p hk hp port I))
    exact pos_of_mul_pos_right h zero_le

end BRW.Merged.Ports
