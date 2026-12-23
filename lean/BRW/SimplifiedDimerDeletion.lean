module

public import BRW.SimplifiedDimerLabels

@[expose] public section

/-! The two-particle deletion estimate at every fixed entrance of the real
dimer. The proof integrates the labelled image inequality on ordinary fields. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The sampled rooted weights satisfy the deletion inequality at a fixed
entrance. No symmetry in the entrance and no distinctness of the physical
bonds are required. The constant is the exact probability of the two-particle cylinder. -/
theorem rooted_deletion (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a)
    {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) {k : ℕ} (hk : 2 ≤ k) :
    insertionFactor p d k * ∑ i ∈ I.erase j, rootedWeight p port (I.erase i) j ≤ rootedWeight p port I j := by
  let L := ↥(I.erase j)
  let x := (port j).inside
  let top (i : L) := upperExit x (port i)
  let C (i : L) := insertionEvent k (top i) (portSteps x (port i))
  let g (i : L) := labelCount port (I.erase i.val) j
  let f (i : L) := (C i).indicator (fun X ↦ g i (Ord.subtree [0,0] X))
  have hm (i : L) : MeasurableSet (C i) := measurableSet_insertionEvent ..
  have hg (i : L) : Measurable (g i) := measurable_labelCount ..
  have hf (i : L) : Measurable (f i) := ((hg i).comp (Ord.measurable_subtree _)).indicator (hm i)
  have hi (i : L) : (∫⁻ X, f i X ∂Ord.law p d) = insertionFactor p d k * rootedWeight p port (I.erase i.val) j := by
    have hj' : j ∈ I.erase i.val := mem_erase.mpr ⟨(mem_erase.mp i.property).1.symm,hj⟩
    dsimp only [f]
    rw [lintegral_indicator (hm i),← lintegral_map (hg i) (Ord.measurable_subtree _),
      insertion_subtree_law p k hk,lintegral_smul_measure,smul_eq_mul,rootedWeight,
      ite_eq_right (nonempty_iff_ne_empty.mp ⟨j,hj'⟩)]
  have hsum (X : Ord.Sample d) : ∑ i : L, f i X ≤ labelCount port I j X := by
    let S := (i : L) × (↥((I.erase i.val).erase j) → List ℕ)
    let test (r : S) : ℝ≥0∞ :=
      if X ∈ C r.1 ∧ Fits port (I.erase r.1.val) j r.2 (Ord.subtree [0,0] X) then 1 else 0
    have he : (∑' r : S, test r) = ∑ i : L, f i X := by
      rw [ENNReal.tsum_sigma',tsum_fintype]
      apply sum_congr rfl
      intro i _
      by_cases h : X ∈ C i <;> simp [test,f,h,g,labelCount]
    rw [← he]
    let F (labels : ↥(I.erase j) → List ℕ) : ℝ≥0∞ := if Fits port I j labels X then 1 else 0
    apply (ENNReal.tsum_le_tsum (g := fun r : S ↦ F (graftLabels top r.1 r.2)) (fun r ↦ ?_)).trans
    · exact ENNReal.tsum_comp_le_tsum_of_injective (graftLabels_injective top) F
    · dsimp only [test]
      split_ifs with h
      · dsimp only [F]; rw [ite_eq_left (graftLabels_fits port r.1 hk h.1 h.2)]
      · exact zero_le
  rw [← sum_coe_sort (I.erase j) (fun i ↦ rootedWeight p port (I.erase i) j),mul_sum]
  simp_rw [← hi]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hf i),rootedWeight,ite_eq_right (nonempty_iff_ne_empty.mp ⟨j,hj⟩)]
  exact lintegral_mono hsum

/-- Each critical nondegenerate offspring law supplies one strictly positive
insertion constant working for all dimer locations, ports, and fixed entrances. -/
theorem exists_rooted_deletion (p : CriticalOffspring) : ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ (a : Site d) (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ), j ∈ I →
      δ * ∑ i ∈ I.erase j, rootedWeight p port (I.erase i) j ≤ rootedWeight p port I j := by
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  have hz := Cut.leaf_probability_pos p
  have hd : 0 < ((2*(d:ℝ≥0∞))⁻¹) := ENNReal.inv_pos.mpr (by finiteness)
  refine ⟨insertionFactor p d k,?_,fun _ port _ _ hj ↦ rooted_deletion p port hj hk⟩
  exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hz.ne')) (pow_ne_zero _ hd.ne'))

end BRW.Simplified.Dimer

