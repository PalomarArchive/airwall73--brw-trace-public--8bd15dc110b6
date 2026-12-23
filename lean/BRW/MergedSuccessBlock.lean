module

public import BRW.MergedUniformBoundary

@[expose] public section

/-! Dec23 §8.3, the two inequalities in the last block estimate.
No convergence of the cost series is needed for this finite bound. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Merged
open Simplified Simplified.Dimer

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem contact_pos (n : ℕ) (ω : SpatialSample d) : 0 < blockContactCount n ω := by
  let e := (spine ω.1 n,spine ω.1 (n+1))
  have hadj : (lattice d).Adj (position 0 ω.2 e.1) (position 0 ω.2 e.2) := by
    refine traverses_adj (kestenTree ω.1) _ _ (w := e.2) ⟨by simp [e,spine],
      spine_mem_kestenTree _ _,?_,Or.inl ⟨?_,rfl⟩⟩
    · simpa [e,spine] using spine_mem_kestenTree ω.1 n
    · simp [e,spine]
  have he : e ∈ contactPairs n ω := by
    refine ⟨spine_mem_kestenTree _ _,spine_mem_kestenTree _ _,?_,List.prefix_refl _,
      (adjacent_norm hadj).le.trans (by decide)⟩
    intro h
    have := h.length_le
    simp [e] at this
  rw [contact_count_eq]
  exact lt_of_lt_of_le (by rw [ite_eq_left he]; exact zero_lt_one)
    (ENNReal.le_tsum (f := fun w ↦ if w ∈ contactPairs n ω then (1:ℝ≥0∞) else 0) e)

namespace Uniform
variable (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

def counted (n : ℕ) (X : Input d) : ℝ :=
  if X ∈ successes (event p hd k) n then 1 / (2 * (blockContactCount n X.1).toReal) else 0

theorem counted_le (n : ℕ) (X : Input d)
    (h : externalRayStep X.1 n →
      ((rayBoundary hd (output p hd X) n).ncard : ℝ≥0∞) ≤ 2 * blockContactCount n X.1) :
    ENNReal.ofReal (counted p hd k n X) ≤ boundaryCost hd (output p hd X) n := by
  unfold counted
  split
  next hn =>
    have hf := free p hd k hn
    rw [boundaryCost,ite_eq_left hf]
    have he : 1 / (2 * (blockContactCount n X.1).toReal) =
        ((2 * blockContactCount n X.1)⁻¹).toReal := by
      simp [ENNReal.toReal_inv,ENNReal.toReal_mul]
    rw [he]
    exact ENNReal.ofReal_toReal_le.trans (ENNReal.inv_le_inv.mpr (h hf.1))
  · simp

theorem block_lower (h6 : 6 ≤ d) :
    ∀ᵐ X ∂inputLaw p d, ∀ N : ℕ, 1 ≤ N →
      let L := ∑ j ∈ range N, (blockContactCount (N+j) X.1).toReal
      let W := ∑ j ∈ range N, counted p hd k (N+j) X
      let S := hitsBlock (successes (event p hd k)) N X
      0 < L ∧ S^2 / (2*L) ≤ W ∧
      ENNReal.ofReal W ≤ ∑ j ∈ range N, boundaryCost hd (output p hd X) (N+j) := by
  have hf : MeasurePreserving Prod.fst (inputLaw p d) (spatialLaw p d) := measurePreserving_fst
  have h5 : 4 < d := by omega
  filter_upwards [hf.quasiMeasurePreserving.ae (contacts_finite_ae h5 p),
    (output_preserving p hd).quasiMeasurePreserving.ae (boundary_le_contacts_ae p h5)]
    with X hX h N hN
  let L (j : ℕ) := (blockContactCount (N+j) X.1).toReal
  have hl (j : ℕ) : 0 < L j := ENNReal.toReal_pos (contact_pos _ X.1).ne' (hX _).2.ne
  have hw (j : ℕ) : 0 ≤ counted p hd k (N+j) X := by
    unfold counted
    split <;> positivity
  have hs : 0 < ∑ j ∈ range N, L j :=
    sum_pos (fun j _ ↦ hl j) ⟨0,mem_range.mpr hN⟩
  refine ⟨hs,(div_le_iff₀ (mul_pos (by norm_num) hs)).mpr ?_,?_⟩
  · dsimp only [hitsBlock]
    rw [mul_sum]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul (range N)
      (fun j _ ↦ hw j) (fun j _ ↦ mul_nonneg (by norm_num) (hl j).le)
    intro j _
    by_cases he : X ∈ successes (event p hd k) (N+j)
    · simp only [counted,ite_eq_left he,Set.indicator_of_mem he,Pi.one_apply,one_pow]
      have hx : 0 < 2 * (blockContactCount (N+j) X.1).toReal := mul_pos (by norm_num) (hl j)
      exact (one_div_mul_cancel hx.ne').ge
    · simp [counted,he]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j)]
    exact sum_le_sum fun j _ ↦ counted_le p hd k (N+j) X (h (N+j))

end Uniform
end BRW.Merged
