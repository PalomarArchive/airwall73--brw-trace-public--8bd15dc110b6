module

public import BRW.ShearerMatching
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-! The finite probability measure for a single bond, followed by conditioning
on all its true pairs. Left and right indices are the terminals at the two
endpoints. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

noncomputable section
namespace BRW.Shearer

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev terminalCount (α β : Type*) [Fintype α] [Fintype β] : ℕ :=
  Fintype.card α + Fintype.card β

def pairProbability (N : ℕ) : ℝ := (4 * (N : ℝ))⁻¹

omit [DecidableEq α] [DecidableEq β] in
private theorem atom_nonneg (s : Finset (α × β)) (hN : 2 ≤ terminalCount α β) :
    0 ≤ atom (pairProbability (terminalCount α β)) s := by
  set N := terminalCount α β
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ pairProbability N := by unfold pairProbability; positivity
  apply mul_nonneg (pow_nonneg hq _)
  apply F_nonneg _ _ _ hq
  calc
    _ ≤ 4 * (N : ℝ) * pairProbability N := by
      apply mul_le_mul_of_nonneg_right _ hq
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast Nat.add_le_add (Nat.sub_le (Fintype.card α) s.card) (Nat.sub_le (Fintype.card β) s.card)
    _ = 1 := mul_inv_cancel₀ (by positivity)

variable (α β) in
/-- The unconditioned law. A bond carrying at most one terminal has the empty matching. -/
def bondLaw : Measure (Finset (α × β)) :=
  if 2 ≤ terminalCount α β then
    ∑ s : Outcome α β, ENNReal.ofReal (atom (pairProbability (terminalCount α β)) s.val) • Measure.dirac s.val
  else Measure.dirac ∅

/-- Inclusion probabilities for every disjoint family of opposite pairs. -/
theorem bondLaw_contains (m : Finset (α × β)) (hm : IsMatching m)
    (hN : 2 ≤ terminalCount α β) :
    bondLaw α β {s | m ⊆ s} = (4 * (terminalCount α β : ℝ≥0∞))⁻¹ ^ m.card := by
  let q := pairProbability (terminalCount α β)
  have hposN : (0 : ℝ) < terminalCount α β := by
    exact_mod_cast (show 0 < terminalCount α β by omega)
  have hq : 0 ≤ q := by dsimp [q, pairProbability]; positivity
  calc
    _ = ∑ s : Outcome α β, ENNReal.ofReal (if m ⊆ s.val then atom q s.val else 0) := by
      rw [bondLaw, ite_eq_left hN, Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro s _
      by_cases he : m ⊆ s.val <;>
        simp [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator,
          he, q]
    _ = ENNReal.ofReal (∑ s : Outcome α β, if m ⊆ s.val then atom q s.val else 0) := by
      symm; apply ENNReal.ofReal_sum_of_nonneg
      intro s _
      split
      · exact atom_nonneg _ hN
      · exact le_rfl
    _ = _ := by
      rw [sum_containing _ _ hm, ENNReal.ofReal_pow hq]
      change (ENNReal.ofReal ((4 * (terminalCount α β : ℝ))⁻¹)) ^ m.card = _
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

instance bondLaw_probability : IsProbabilityMeasure (bondLaw α β) := by
  refine ⟨?_⟩
  by_cases hN : 2 ≤ terminalCount α β
  · simpa using bondLaw_contains (∅ : Finset (α × β)) empty_isMatching hN
  · simp [bondLaw, hN]

theorem bondLaw_matching : ∀ᵐ s ∂bondLaw α β, IsMatching s := by
  by_cases hN : 2 ≤ terminalCount α β
  · rw [bondLaw, ite_eq_left hN, ae_finsetSum_measure_iff]
    intro s _
    exact Measure.ae_smul_measure (by simpa only [ae_dirac_eq, Filter.eventually_pure] using s.property) _
  · simpa only [bondLaw, ite_eq_right hN, ae_dirac_eq, Filter.eventually_pure] using (empty_isMatching (α := α) (β := β))

/-- Complete a bond by conditioning on the true pairs. -/
def conditionedLaw (t : Finset (α × β)) : Measure (Finset (α × β)) :=
  if 2 ≤ terminalCount α β then cond (bondLaw α β) {s | t ⊆ s} else Measure.dirac ∅

private theorem contains_ne_zero (t : Finset (α × β)) (ht : IsMatching t)
    (hN : 2 ≤ terminalCount α β) : bondLaw α β {s | t ⊆ s} ≠ 0 := by
  rw [bondLaw_contains _ ht hN]
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))

theorem conditionedLaw_probability (t : Finset (α × β)) (ht : IsMatching t) :
    IsProbabilityMeasure (conditionedLaw t) := by
  by_cases hN : 2 ≤ terminalCount α β
  · rw [conditionedLaw, ite_eq_left hN]
    exact cond_isProbabilityMeasure (contains_ne_zero t ht hN)
  · rw [conditionedLaw, ite_eq_right hN]
    infer_instance

theorem conditionedLaw_contains_true (t : Finset (α × β)) (ht : IsMatching t)
    (hN : 2 ≤ terminalCount α β) : conditionedLaw t {s | t ⊆ s} = 1 := by
  rw [conditionedLaw, ite_eq_left hN]
  exact cond_apply_self (contains_ne_zero t ht hN) (measure_ne_top _ _)

theorem conditionedLaw_matching (t : Finset (α × β)) :
    ∀ᵐ s ∂conditionedLaw t, IsMatching s := by
  by_cases hN : 2 ≤ terminalCount α β
  · rw [conditionedLaw, ite_eq_left hN]
    exact cond_absolutelyContinuous.ae_le bondLaw_matching
  · rw [conditionedLaw, ite_eq_right hN]
    simpa only [ae_dirac_eq, Filter.eventually_pure] using (empty_isMatching (α := α) (β := β))

end BRW.Shearer
