module

public import BRW.SimplifiedForestNorm

@[expose] public section

/-! The stopped round on an arbitrary finite list. A response either kills
the exploration or moves one particle to the processed tally. The proof
conditions successively on the disjoint response cylinders. Child trees are
processed in list order before the other selected roots. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration

/-- Test the remaining forest with at most N particles available for inspection. -/
def cappedTest {Q : Finset (Site 5)} (h : ℝ) (N : ℕ) (v s : Tally Q) : ℝ≥0∞ :=
  if s.size ≤ N then tailTest h v s else 0

/-- Once one round has contributed at most cap, exceeding h+cap requires
the unexamined forest itself to contribute strictly more than h. -/
theorem cappedTest_le_remaining {Q : Finset (Site 5)} (h cap : ℝ) (N : ℕ) (v s : Tally Q)
    (hv : ‖tallyVector v‖ ≤ cap) : cappedTest (h+cap) N v s ≤ tailTest h 0 s := by
  have he := norm_add_le (tallyVector v) (tallyVector s)
  rw [← tallyVector_add] at he
  unfold cappedTest tailTest
  simp only [zero_add]
  split_ifs <;> first | exact zero_le | rfl | (expose_names; simp_all; linarith)

/-- A response which traverses the specified bond contributes no avoiding trajectory. -/
theorem cappedTest_crossing {Q : Finset (Site 5)} (h : ℝ) (N : ℕ) (v a s : Tally Q)
    (ha : a.clear ≠ true) : cappedTest h N v (a+s) = 0 := by
  have hc : (a+s).clear ≠ true := by
    change ¬ (a.clear && s.clear) = true
    simp [ha]
  simp [cappedTest,tailTest,hc]

/-- A no-hit inspection uses one unit of the remaining horizon and transfers
the parent's box visit to the processed tally. -/
theorem cappedTest_inspect {Q : Finset (Site 5)} (h : ℝ) (N : ℕ) (v a s : Tally Q)
    (hs : a.size=1) (hc : a.clear=true) :
    cappedTest h (N+1) v (a+s) = cappedTest h N (v+a) s := by
  have hsize : (a+s).size = s.size+1 := by change a.size+s.size = _; rw [hs,Nat.add_comm]
  have hclear : (a+s).clear = s.clear := by change (a.clear && s.clear) = _; simp [hc]
  simp only [cappedTest,tailTest,hsize,hclear,Nat.add_le_add_iff_right,add_assoc]

/-- On a no-hit response both alternatives in the restart test are preserved. -/
theorem roundTest_inspect {Q : Finset (Site 5)} (u : ℝ) (flag : Prop) (v a s : Tally Q)
    (hc : a.clear=true) : roundTest u flag v (a+s) = roundTest u flag (v+a) s := by
  have hclear : (a+s).clear = s.clear := by change (a.clear && s.clear) = _; simp [hc]
  simp only [roundTest,hclear,add_assoc]

/-- At threshold or exhaustion, a surviving trajectory enters the next
round on the remaining roots. If every root was processed, the strict tail is empty. -/
theorem stopped_at_boundary (p : CriticalOffspring) {Q} (b e : Site 5) (u h : ℝ) (q : ℝ≥0∞)
    (prior : ∀ xs, forestAverage p Q b e xs (tailTest h 0) ≤ q) (hh : 0 ≤ h)
    (N : ℕ) (v : Tally Q) (active reserve : List (Site 5)) (flag : Prop)
    (hf : reserve ≠ [] → flag) (hv : ‖tallyVector v‖ ≤ u+1)
    (stop : u ≤ ‖tallyVector v‖ ∨ active = []) :
    forestAverage p Q b e (active++reserve) (cappedTest (h+(u+1)) N v) ≤
      q * forestAverage p Q b e active (roundTest u flag v) := by
  have htail := (forestAverage_mono p b e (active++reserve) (fun s ↦ cappedTest_le_remaining h _ N v s hv)).trans (prior _)
  rcases stop with hu | rfl
  · have hr : roundTest u flag v = fun _ ↦ 1 := by
      funext s
      exact ite_eq_left (Or.inl (hu.trans (norm_tallyVector_le_add v s)))
    rwa [hr,forestAverage_const,mul_one]
  · by_cases hr : reserve = []
    · subst reserve
      have hnorm : ¬ h+(u+1) < ‖tallyVector v‖ := by linarith
      simp [forestAverage,cappedTest,tailTest,hnorm]
    · have hs : roundTest u flag v (0 : Tally Q) = 1 :=
        ite_eq_left (Or.inr ⟨hf hr,rfl⟩)
      simpa only [forestAverage,hs,mul_one] using htail

/-- Conditional continuation bound for a concrete stopped round. The induction is
over the outstanding progeny, not a preassigned deterministic cut in the tree.
At each inspection both probabilities use the very same response cylinder. -/
theorem stopped_round (p : CriticalOffspring) {Q} (b e : Site 5) (u h : ℝ) (q : ℝ≥0∞)
    (prior : ∀ xs, forestAverage p Q b e xs (tailTest h 0) ≤ q) (hh : 0 ≤ h)
    (N : ℕ) (v : Tally Q) (active reserve : List (Site 5)) (flag : Prop)
    (hf : reserve ≠ [] → flag) (hv : ‖tallyVector v‖ ≤ u+1) :
    forestAverage p Q b e (active++reserve) (cappedTest (h+(u+1)) N v) ≤
      q * forestAverage p Q b e active (roundTest u flag v) := by
  induction N generalizing v active with
  | zero =>
    cases active with
    | nil => exact stopped_at_boundary p b e u h q prior hh 0 v [] reserve flag hf hv (.inr rfl)
    | cons x xs =>
      rw [List.cons_append,forestAverage_inspect]
      have hz (a : Response) (s : Tally Q) : cappedTest (h+(u+1)) 0 v (parentTally Q b e x a.2+s) = 0 := by
        apply ite_eq_right
        change ¬ 1+s.size ≤ 0
        omega
      simp only [hz,forestAverage_const,mul_zero,tsum_zero,zero_le]
  | succ N ih =>
    by_cases ht : u ≤ ‖tallyVector v‖
    · exact stopped_at_boundary p b e u h q prior hh _ v active reserve flag hf hv (.inl ht)
    cases active with
    | nil => exact stopped_at_boundary p b e u h q prior hh _ v [] reserve flag hf hv (.inr rfl)
    | cons x xs =>
      rw [List.cons_append,forestAverage_inspect,forestAverage_inspect,← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum; intro a
      rw [mul_left_comm q]
      apply mul_le_mul_right
      let node := parentTally Q b e x a.2
      by_cases hc : node.clear=true
      · have hn : ‖tallyVector (v+node)‖ ≤ u+1 := by
          rw [tallyVector_add]
          exact (norm_add_le ..).trans (add_le_add (le_of_not_ge ht) (norm_parentTally_le Q b e x a))
        have h1 (s : Tally Q) := cappedTest_inspect (h+(u+1)) N v node s rfl hc
        have h2 (s : Tally Q) := roundTest_inspect u flag v node s hc
        change forestAverage p Q b e _ (fun s ↦ cappedTest _ _ v (node+s)) ≤
          q * forestAverage p Q b e _ (fun s ↦ roundTest u flag v (node+s))
        simp only [h1,h2,← List.append_assoc]
        exact ih (v+node) (childSites x a++xs) hn
      · have hz (s : Tally Q) := cappedTest_crossing (h+(u+1)) (N+1) v node s hc
        change forestAverage p Q b e _ (fun s ↦ cappedTest _ _ v (node+s)) ≤ _
        simp only [hz,forestAverage_const,zero_le]

end BRW.Simplified.Exploration
