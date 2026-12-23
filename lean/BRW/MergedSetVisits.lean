module

public import BRW.OrdinaryPoint
import all BRW.OrdinaryPoint

@[expose] public section

/-! Occupation of an arbitrary finite set by an ordinary tree.
Summing *before* taking the square retains the mixed site terms.
Used for the additional lower bound in the discussion after Lemma 5.3. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.Region
open Ord
open BRW.Ord (truncVisits rootVisit arrival childSample branches Branches branchLaw step)
open private trunc_mono trunc_sup measurable_trunc measurable_arrival trunc_succ branches_law root_law
  branchProb lintegral_childSum lintegral_childSum_sq from BRW.OrdinaryPoint
attribute [local instance] branchProb

variable {d : ℕ} (Q : Finset (Site d))

def count (x : Site d) (t : Sample d) := ∑ y ∈ Q, visits x y t
def early (n : ℕ) (x : Site d) (t : Sample d) := ∑ y ∈ Q, truncVisits n x y t
def beginAt (n : ℕ) (x : Site d) (t : Sample d) := early Q n (x+dirVec (t.2 [])) t
def initial (x : Site d) := ∑ y ∈ Q, rootVisit x y

theorem measurable_count (x : Site d) : Measurable (count Q x) :=
  measurable_sum _ fun _ _ ↦ measurable_visits _ _

theorem measurable_early (n : ℕ) (x : Site d) : Measurable (early Q n x) :=
  measurable_sum _ fun _ _ ↦ measurable_trunc _ _ _

theorem measurable_beginAt (n : ℕ) (x : Site d) : Measurable (beginAt Q n x) := by
  change Measurable (fun t ↦ ∑ y ∈ Q, arrival n x y t)
  exact measurable_sum _ fun _ _ ↦ measurable_arrival _ _ _

theorem early_mono (x : Site d) : Monotone (fun n ↦ early Q n x) :=
  fun _ _ h t ↦ sum_le_sum fun y _ ↦ trunc_mono x y h t

theorem early_limit (x : Site d) (t : Sample d) : (⨆ n, early Q n x t) = count Q x t := by
  induction Q using Finset.induction_on with
  | empty => simp [early,count]
  | @insert a Q ha ih =>
    have ht (n : ℕ) : early (insert a Q) n x t = truncVisits n x a t + early Q n x t :=
      sum_insert ha
    simp_rw [ht]
    rw [← ENNReal.iSup_add_iSup_of_monotone (fun i j hij ↦ trunc_mono x a hij t)
      (fun i j hij ↦ early_mono Q x hij t),trunc_sup,ih]
    exact (sum_insert ha).symm

theorem early_split (n : ℕ) (x : Site d) (t : Sample d) :
    early Q (n+1) x t = initial Q x +
      ∑ j ∈ range (t.1 []), beginAt Q n x (childSample t j) := by
  unfold early
  simp_rw [trunc_succ,sum_add_distrib]
  rw [sum_comm]
  rfl

variable [NeZero d]

def g (x : Site d) := ∑ y ∈ Q, srwGreen x y

theorem count_mean (p : CriticalOffspring) (x : Site d) :
    (∫⁻ t, count Q x t ∂law p d) = g Q x := by
  unfold count
  rw [lintegral_finsetSum _ fun _ _ ↦ measurable_visits _ _]
  exact sum_congr rfl fun y _ ↦ visits_mean p x y

private theorem child_data (n : ℕ) :
    ∃ F : Site d → Branches d → ℝ≥0∞, (∀ v, Measurable (F v)) ∧
      ∀ v t, early Q n v t = F v (branches t) := by
  cases n with
  | zero => exact ⟨fun _ _ ↦ 0,fun _ ↦ measurable_const,by simp [early,truncVisits,localTime]⟩
  | succ n =>
    refine ⟨fun v q ↦ initial Q v + ∑ j ∈ range q.1, beginAt Q n v (q.2 j),
      fun v ↦ ?_,early_split Q n⟩
    exact measurable_from_prod_countable_right fun k ↦ measurable_const.add
      ((range k).measurable_sum fun j _ ↦ (measurable_beginAt Q n v).comp (measurable_pi_apply j))

def square (p : CriticalOffspring) (n : ℕ) (x : Site d) :=
  ∫⁻ t, early Q n x t ^ 2 ∂law p d

theorem shifted_square (p : CriticalOffspring) (n : ℕ) (x : Site d) :
    (∫⁻ t, beginAt Q n x t ^ 2 ∂law p d) = step (square Q p n) x := by
  obtain ⟨F,hF,he⟩ := child_data Q n
  let H (q : Dir d × Branches d) := F (x + dirVec q.1) q.2 ^ 2
  have hH : Measurable H := measurable_from_prod_countable_right fun a ↦
    (hF (x + dirVec a)).pow_const 2
  have hf (v : Site d) : (∫⁻ b, F v b ^ 2 ∂branchLaw p d) = square Q p n v := by
    rw [← (branches_law p).lintegral_comp ((hF v).pow_const 2)]
    exact lintegral_congr fun t ↦ congrArg (· ^ 2) (he v t).symm
  let V (a : Dir d) := x + dirVec a
  let M := square Q p n
  calc
    _ = ∫⁻ t, H (t.2 [], branches t) ∂law p d :=
      lintegral_congr fun t ↦ congrArg (· ^ 2) (he _ t)
    _ = ∫⁻ a, M (V a) ∂stepLaw d := by
      rw [(root_law p).lintegral_comp hH,lintegral_prod _ hH.aemeasurable]
      exact lintegral_congr fun a ↦ hf (V a)
    _ = ∫⁻ v, M v ∂(stepLaw d).map V :=
      (lintegral_map (measurable_of_countable M) (measurable_of_countable V)).symm
    _ = _ := by
      rw [lintegral_countable']
      refine tsum_congr fun v ↦ ?_
      rw [Measure.map_apply (measurable_of_countable V) (measurableSet_singleton v),mul_comm]
      rfl

end BRW.Merged.Region
