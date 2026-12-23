module

public import BRW.SimplifiedParticleTally

@[expose] public section

/-! Iterated integrals of the occupation, size and avoidance of a finite
ordinary forest. The functions tested below may be arbitrary on the countable
space of tallies. All averages are under the actual product law of the trees. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration

/-- Expectation of a test of the pooled statistics of independent roots in list order. -/
def forestAverage (p : CriticalOffspring) (Q : Finset (Site 5)) (b e : Site 5) :
    List (Site 5) → (Tally Q → ℝ≥0∞) → ℝ≥0∞
  | [], f => f 0
  | x :: xs, f => ∫⁻ t, forestAverage p Q b e xs (fun s ↦ f (treeTally Q b e x t + s)) ∂Ord.law p 5

/-- Forest expectations preserve pointwise inequalities. -/
theorem forestAverage_mono (p : CriticalOffspring) {Q} (b e : Site 5) (xs : List (Site 5))
    {f g : Tally Q → ℝ≥0∞} (h : ∀ s, f s ≤ g s) :
    forestAverage p Q b e xs f ≤ forestAverage p Q b e xs g := by
  induction xs generalizing f g with
  | nil => exact h 0
  | cons x xs ih => exact lintegral_mono fun _ ↦ ih (fun _ ↦ h _)

/-- The expectation of a constant on any finite forest is that constant. -/
theorem forestAverage_const (p : CriticalOffspring) {Q} (b e : Site 5) (xs : List (Site 5)) (a : ℝ≥0∞) :
    forestAverage p Q b e xs (fun _ ↦ a) = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forestAverage,ih]

/-- A fixed nonnegative extended-real weight commutes with a forest average. -/
theorem forestAverage_mul (p : CriticalOffspring) {Q} (b e : Site 5) (xs : List (Site 5))
    (a : ℝ≥0∞) (f : Tally Q → ℝ≥0∞) :
    forestAverage p Q b e xs (fun s ↦ a * f s) = a * forestAverage p Q b e xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [forestAverage,ih]
    apply lintegral_const_mul
    exact (measurable_of_countable (fun v : Tally Q ↦ forestAverage p Q b e xs (fun s ↦ f (v+s)))).comp
      (measurable_treeTally Q b e x)

/-- Selected and unselected lists may be integrated separately, including repeated sites. -/
theorem forestAverage_append (p : CriticalOffspring) {Q} (b e : Site 5) (xs ys : List (Site 5))
    (f : Tally Q → ℝ≥0∞) :
    forestAverage p Q b e (xs++ys) f =
      forestAverage p Q b e xs (fun s ↦ forestAverage p Q b e ys (fun a ↦ f (s+a))) := by
  induction xs generalizing f with
  | nil => simp [forestAverage]
  | cons x xs ih => simp only [List.cons_append,forestAverage,ih,add_assoc]

/-- The iterated average is exactly the integral of the pool on the original finite product. -/
theorem forestAverage_ofFn (p : CriticalOffspring) {Q} (b e : Site 5) {n : ℕ}
    (x : Fin n → Site 5) (f : Tally Q → ℝ≥0∞) :
    forestAverage p Q b e (List.ofFn x) f =
      ∫⁻ T, f (∑ i, treeTally Q b e (x i) (T i)) ∂forestLaw p n := by
  induction n generalizing f with
  | zero =>
    have : IsProbabilityMeasure (forestLaw p 0) := by dsimp [forestLaw]; infer_instance
    simp [forestAverage]
  | succ n ih =>
    have : IsProbabilityMeasure (forestLaw p n) := by dsimp [forestLaw]; infer_instance
    let split (T : Fin (n+1) → Ord.Sample 5) := (T 0, fun j : Fin n ↦ T j.succ)
    have hp : MeasurePreserving split (forestLaw p (n+1)) ((Ord.law p 5).prod (forestLaw p n)) := by
      unfold forestLaw BranchingProcess.fieldMeasure
      simp only [Measure.infinitePi_eq_pi]
      have hs : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Ord.Sample 5) 0 :
          (Fin (n+1) → Ord.Sample 5) → _) = split := by
        funext T
        apply Prod.ext rfl
        funext j
        change T ((0 : Fin (n+1)).succAbove j) = T j.succ
        rw [Fin.zero_succAbove]
      rw [← hs]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ Ord.law p 5) 0
    let g (q : Ord.Sample 5 × (Fin n → Ord.Sample 5)) :=
      f (treeTally Q b e (x 0) q.1 + ∑ j, treeTally Q b e (x j.succ) (q.2 j))
    have hm : Measurable g := by
      let read (q : Ord.Sample 5 × (Fin n → Ord.Sample 5)) :=
        (treeTally Q b e (x 0) q.1,fun j : Fin n ↦ treeTally Q b e (x j.succ) (q.2 j))
      exact (measurable_of_countable (fun a : Tally Q × (Fin n → Tally Q) ↦ f (a.1 + ∑ j, a.2 j))).comp
        (((measurable_treeTally _ _ _ _).comp measurable_fst).prodMk (Measurable.of_eval fun j ↦
          (measurable_treeTally _ _ _ _).comp ((measurable_pi_apply j).comp measurable_snd)))
    have he (T : Fin (n+1) → Ord.Sample 5) : f (∑ i, treeTally Q b e (x i) (T i)) = g (split T) := by
      rw [Fin.sum_univ_succ]
    simp_rw [he]
    rw [hp.lintegral_comp hm,lintegral_prod _ hm.aemeasurable,List.ofFn_succ,forestAverage]
    exact lintegral_congr fun t ↦ ih _ _

/-- Increasing the finite inspection budget exhausts all pooled tallies of the genuine forest. -/
theorem forestAverage_size_limit (p : CriticalOffspring) {Q} (b e : Site 5) (xs : List (Site 5))
    (f : Tally Q → ℝ≥0∞) :
    forestAverage p Q b e xs f =
      ⨆ N : ℕ, forestAverage p Q b e xs (fun s ↦ if s.size ≤ N then f s else 0) := by
  let v (T : Fin xs.length → Ord.Sample 5) := ∑ i, treeTally Q b e (xs.get i) (T i)
  have havg (g : Tally Q → ℝ≥0∞) : forestAverage p Q b e xs g = ∫⁻ T, g (v T) ∂forestLaw p xs.length := by
    simpa only [List.ofFn_get,v] using forestAverage_ofFn p b e xs.get g
  simp_rw [havg]
  have hm : Measurable v := (measurable_of_countable (fun a : Fin xs.length → Tally Q ↦ ∑ i, a i)).comp
    (Measurable.of_eval fun i ↦ (measurable_treeTally _ _ _ _).comp (measurable_pi_apply i))
  rw [← lintegral_iSup (f := fun N T ↦ if (v T).size ≤ N then f (v T) else 0)
    (fun N ↦ (measurable_of_countable (fun a : Tally Q ↦ if a.size ≤ N then f a else 0)).comp hm)
    (fun _ _ hj T ↦ by dsimp only; split_ifs <;> first | rfl | exact zero_le | omega)]
  apply lintegral_congr; intro T
  apply le_antisymm
  · exact le_iSup_of_le (v T).size (by simp [v])
  · apply iSup_le; intro k; split_ifs <;> simp [v]

end BRW.Simplified.Exploration
