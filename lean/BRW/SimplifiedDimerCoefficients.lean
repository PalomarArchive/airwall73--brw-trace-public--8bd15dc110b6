module

public import BRW.SimplifiedDimerDeletion

@[expose] public section

/-! The uniform deletion estimate and the positive expansion for the dimer
weights once the rooted probabilities have been identified across entrances.
Only two distinct entrance choices are needed for the factor two. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The entrance invariance needed to identify all the sampled rooted weights
with the cyclic-order sum in the manuscript. -/
def EntranceIndependent (p : CriticalOffspring) (d : ℕ) [NeZero d] : Prop :=
  ∀ (a : Site d) (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ), j ∈ I →
    weight p port I = rootedWeight p port I j

/-- The genuine two-particle bound at fixed entrances, together with entrance
invariance, bounds the sum over deletion of every label, including the entrance itself. -/
theorem deletion_of_entrance (p : CriticalOffspring) (h : EntranceIndependent p d) :
    ∃ C : ℝ≥0, ∀ (a : Site d) (port : ℕ → Port a) (I : Finset ℕ),
      ∑ i ∈ I, (weight p port (I.erase i)).toNNReal ≤ C*(weight p port I).toNNReal := by
  obtain ⟨δ,hδ,hd⟩ := exists_rooted_deletion (d := d) p
  let γ := min δ (p.μ 0)
  have hγ : 0 < γ := lt_min hδ (Cut.leaf_probability_pos p)
  have hfin : γ ≠ ⊤ := ((min_le_right ..).trans_lt (p.μ.apply_lt_top 0)).ne
  let u := γ.toNNReal
  have hu : 0 < u := ENNReal.toNNReal_pos hγ.ne' hfin
  refine ⟨2/u,fun a port I ↦ ?_⟩
  let w (A : Finset ℕ) := (weight p port A).toNNReal
  have hco (A : Finset ℕ) : (w A : ℝ≥0∞) = weight p port A := ENNReal.coe_toNNReal (weight_ne_top p port A)
  have fixed (j : ℕ) (hj : j ∈ I) : u * ∑ i ∈ I.erase j, w (I.erase i) ≤ w I := by
    have he := hd a port I j hj
    rw [← h a port I j hj] at he
    have hh (i : ℕ) (hi : i ∈ I.erase j) : weight p port (I.erase i) = rootedWeight p port (I.erase i) j :=
      h a port _ j (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hj⟩)
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_mul,show (u:ℝ≥0∞)=γ from ENNReal.coe_toNNReal hfin,ENNReal.ofNNReal_finsetSum,hco]
    simp_rw [hco]
    rw [sum_congr rfl hh]
    exact (mul_le_mul_left (min_le_left δ (p.μ 0)) _).trans he
  have all : u * ∑ i ∈ I, w (I.erase i) ≤ 2*w I := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · simp
    rw [← I.add_sum_erase (fun i ↦ w (I.erase i)) hj,mul_add,two_mul]
    rcases (I.erase j).eq_empty_or_nonempty with he | ⟨l,hl⟩
    · have hI : I={j} := by rw [← insert_erase hj,he]; rfl
      have hem : w ∅ = 1 := by simp [w,weight]
      have hleaf : u ≤ w I := by
        apply ENNReal.coe_le_coe.mp
        rw [show (u:ℝ≥0∞)=γ from ENNReal.coe_toNNReal hfin,hco,h a port I j hj,hI]
        exact (min_le_right ..).trans (singleton_weight_lower p port j)
      rw [he,hem,mul_one,sum_empty,mul_zero,add_zero]
      exact hleaf.trans (le_self_add)
    · have hother := fixed l (mem_of_mem_erase hl)
      have hsingle := single_le_sum (s := I.erase l) (f := fun i ↦ w (I.erase i)) (fun _ _ ↦ zero_le)
        (mem_erase.mpr ⟨(mem_erase.mp hl).1.symm,hj⟩)
      exact add_le_add ((mul_le_mul_right hsingle u).trans hother) (fixed j hj)
  change _ ≤ (2/u)*w I
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
  exact all

/-- Lemma 6.1 for the sampled weights conditional solely on their equality
across entrances. The deletion constant has already been obtained from the dimer graft. -/
theorem coefficients_of_entrance (p : CriticalOffspring) (h : EntranceIndependent p d) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (a : Site d) (port : ℕ → Port a),
      ∃ B : Finset ℕ → ℝ≥0, ∀ I, 0 < B I ∧
        weight p port I = ∑ J ∈ I.powerset, (B J : ℝ≥0∞)*(ε:ℝ≥0∞)^(I.card-J.card) := by
  obtain ⟨C,hC⟩ := deletion_of_entrance p h
  exact coefficients_of_deletion p C hC

end BRW.Simplified.Dimer

