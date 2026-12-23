module

public import BRW.MergedCapacityVisit
import all BRW.OrdinaryPoint

@[expose] public section

/-! The probability of a successful child is the one-step average
of the hitting probability. The child's incoming step is independent
of the tree grown from its landing site. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Capacity
open BRW.Ord
open BRW.Ord (childSample Branches branches branchLaw)
open private branches_law branchProb root_law from BRW.OrdinaryPoint
attribute [local instance] branchProb

variable {d : ℕ} (Q : Finset (Site d))

private def outcome (x : Site d) (b : Branches d) : ℝ≥0∞ :=
  if x ∈ Q ∨ ∃ j ∈ range b.1, b.2 j ∈ visitsSet Q (x + dirVec ((b.2 j).2 [])) then 1 else 0

private theorem outcome_eq (x : Site d) (t : Sample d) :
    success Q x t = outcome Q x (branches t) := by
  unfold success outcome
  exact if_congr (children Q x t) rfl rfl

private theorem outcome_measurable (x : Site d) : Measurable (outcome Q x) := by
  apply measurable_from_prod_countable_right
  intro k
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_or,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.union (MeasurableSet.const _) (MeasurableSet.iUnion fun j ↦
    MeasurableSet.inter (MeasurableSet.const _) ?_)
  have he : MeasurableSet {t : Sample d | t ∈ visitsSet Q (x + dirVec (t.2 []))} := by
    have h := measurableSet_eq_fun (measurable_enters Q x) (measurable_const (a := (1:ℝ≥0∞)))
    simpa [enters,success] using h
  exact (measurable_pi_apply (X := fun _ : ℕ ↦ Sample d) j) he

variable [NeZero d]

def one (f : Site d → ℝ≥0∞) (x : Site d) := ∑' y, srwStep x y * f y

theorem enters_mean (p : CriticalOffspring) (x : Site d) :
    (∫⁻ t, enters Q x t ∂law p d) = one (hitE Q p) x := by
  let H (q : Dir d × Branches d) := outcome Q (x + dirVec q.1) q.2
  have hH : Measurable H := measurable_from_prod_countable_right fun a ↦
    outcome_measurable Q (x + dirVec a)
  have hf (v : Site d) : (∫⁻ b, outcome Q v b ∂branchLaw p d) = hitE Q p v := by
    rw [← (branches_law p).lintegral_comp (outcome_measurable Q v),← hit_mean]
    exact lintegral_congr fun t ↦ (outcome_eq Q v t).symm
  let V (a : Dir d) := x + dirVec a
  calc
    _ = ∫⁻ t, H (t.2 [], branches t) ∂law p d := lintegral_congr fun t ↦ outcome_eq Q _ t
    _ = ∫⁻ a, hitE Q p (V a) ∂stepLaw d := by
      rw [(root_law p).lintegral_comp hH,lintegral_prod _ hH.aemeasurable]
      exact lintegral_congr fun a ↦ hf (V a)
    _ = ∫⁻ v, hitE Q p v ∂(stepLaw d).map V :=
      (lintegral_map (measurable_of_countable _) (measurable_of_countable V)).symm
    _ = _ := by
      rw [lintegral_countable']
      refine tsum_congr fun v ↦ ?_
      rw [Measure.map_apply (measurable_of_countable V) (measurableSet_singleton v),mul_comm]
      rfl

end BRW.Merged.Capacity
