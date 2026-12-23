module

public import BRW.MergedGenerating
import all BRW.MergedGenerating

@[expose] public section

/-! The coefficient in the survival recursion of Lemma 5.2 is the
whole probability of two or more children. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Tree
open private means probs geom_bounds term_bound from BRW.MergedGenerating

variable (p : CriticalOffspring)

def branchProb := p.μ.toMeasure.real {k | 2 ≤ k}

theorem branchProb_pos : 0 < branchProb p := by
  obtain ⟨k,hk,hp⟩ := Colonies.exists_bud_offspring_count p
  refine lt_of_lt_of_le ?_ (measureReal_mono (μ := p.μ.toMeasure)
    (Set.singleton_subset_iff.mpr (show k ∈ {n : ℕ | 2 ≤ n} from hk)))
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_pos hp.ne' (p.μ.apply_ne_top k)

private theorem geom_gap {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hk : 2 ≤ k) :
    geom s k + (1 - s) ≤ k := by
  induction k, hk using Nat.le_induction with
  | base => simp [geom,Finset.sum_range_succ]; linarith
  | succ k hk ih =>
    rw [show geom s (k+1) = geom s k + s^k from sum_range_succ _ _, Nat.cast_succ]
    linarith [pow_le_one₀ hs.1 hs.2 (n := k)]

theorem survival_quadratic (n : ℕ) :
    survival p (n+1) ≤ survival p n - branchProb p * survival p n ^ 2 := by
  let A := {k : ℕ | 2 ≤ k}
  let a (k : ℕ) := (A.indicator p.μ k).toReal
  have ha (k : ℕ) : A.indicator p.μ k ≠ ⊤ := by
    by_cases hk : k ∈ A <;> simp [hk,p.μ.apply_ne_top]
  have hs : HasSum a (branchProb p) := by
    have h := p.μ.toMeasure_apply_eq_tsum A
    have hf : (∑' k, A.indicator p.μ k) ≠ ⊤ := h ▸ measure_ne_top _ _
    refine (ENNReal.summable_toReal hf).hasSum_iff.mpr ?_
    rw [← ENNReal.tsum_toReal_eq ha, ← h]
    rfl
  let s := (died p n).val
  have hm : s ∈ Set.Icc (0 : ℝ) 1 := (died p n).property
  have hgeom := Summable.of_norm_bounded (means p).summable (term_bound p hm)
  have hsum := hgeom.hasSum.add (hs.mul_right (1-s))
  have hb : meanGeom p s + branchProb p * (1 - s) ≤ 1 := by
    refine hasSum_le (fun k ↦ ?_) hsum (means p)
    by_cases hk : k ∈ A
    · simp only [a, Set.indicator_of_mem hk, ← mul_add]
      exact mul_le_mul_of_nonneg_left (geom_gap hm k hk) ENNReal.toReal_nonneg
    · simp only [a, Set.indicator_of_notMem hk,ENNReal.toReal_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (geom_bounds hm k).2 ENNReal.toReal_nonneg
  have he : meanGeom p s * (1 - s) = survival p (n+1) := by
    rw [gf_identity p hm,survival_succ,← gf_pgf]
  have hq : 1 - s = survival p n := sub_sub_cancel _ _
  rw [hq] at hb he
  linarith [mul_le_mul_of_nonneg_right hb (survival_pos p n).le]

theorem inverse_survival_step (n : ℕ) :
    1 / survival p n + branchProb p ≤ 1 / survival p (n+1) := by
  have hn := survival_pos p n
  have hk := survival_pos p (n+1)
  have ht := survival_antitone p (Nat.le_succ n)
  have hu := mul_le_mul_of_nonneg_left ht (mul_pos (branchProb_pos p) hn).le
  field_simp
  linarith [survival_quadratic p n]

end BRW.Merged.Tree
