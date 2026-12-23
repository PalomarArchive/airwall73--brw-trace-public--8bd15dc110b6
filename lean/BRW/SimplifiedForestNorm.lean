module

public import BRW.SimplifiedForestInspection

@[expose] public section

/-! The norm and avoidance tests for the stopping recursion are exactly the
tests on the pooled local times of the original product forest. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration
open BRW.Five (avoids)

/-- The Euclidean occupation vector of a pooled tally. -/
def tallyVector {Q : Finset (Site 5)} (s : Tally Q) : EuclideanSpace ℝ Q :=
  WithLp.toLp 2 (fun w ↦ (s.counts w : ℝ))

/-- The empty forest contributes zero visits. -/
@[simp] theorem tallyVector_zero (Q : Finset (Site 5)) : tallyVector (0 : Tally Q) = 0 := by
  ext w
  exact Nat.cast_zero

/-- Counts add before their Euclidean norm is taken. -/
theorem tallyVector_add {Q : Finset (Site 5)} (s v : Tally Q) :
    tallyVector (s+v) = tallyVector s + tallyVector v := by
  ext w
  exact Nat.cast_add _ _

/-- Nonnegative counts imply that adding a pending forest cannot reduce the norm. -/
theorem norm_tallyVector_le_add {Q : Finset (Site 5)} (s v : Tally Q) :
    ‖tallyVector s‖ ≤ ‖tallyVector (s+v)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum; intro w _
  change (s.counts w : ℝ)^2 ≤ ((s.counts w + v.counts w : ℕ) : ℝ)^2
  gcongr
  exact Nat.le_add_right _ _

/-- Counting the inspected parent increases the norm by at most one. -/
theorem norm_parentTally_le (Q : Finset (Site 5)) (b e x : Site 5) (a : Response) :
    ‖tallyVector (parentTally Q b e x a.2)‖ ≤ 1 := by
  have hv : tallyVector (parentTally Q b e x a.2) = visitAt Q x := by
    ext w
    rw [visitAt_coord]
    change ((if x=w.val then 1 else 0 : ℕ) : ℝ) = _
    split_ifs <;> simp
  rw [hv]
  exact norm_visitAt_le _ _

/-- The squared norm of the summed tally is the original squared forest occupation. -/
theorem tally_square_eq {n : ℕ} (Q : Finset (Site 5)) (b e : Site 5) (x : Fin n → Site 5)
    (T : Fin n → Ord.Sample 5) (ht : ∀ i, (ordinaryTree (T i).1 : Set (List ℕ)).Finite) :
    ENNReal.ofReal (‖tallyVector (∑ i, treeTally Q b e (x i) (T i))‖^2) = forestSquare x Q T := by
  let f i := treeTally Q b e (x i) (T i)
  rw [EuclideanSpace.real_norm_sq_eq,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  unfold forestSquare
  rw [← Q.sum_attach]
  apply sum_congr rfl
  intro w _
  change ENNReal.ofReal (((∑ i, f i).counts w : ℝ)^2) = _
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,(tally_sum_counts _ _).2,Nat.cast_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ natCount_visits (T i) (ht i) _ _

/-- An event on avoidance and squared occupation has exactly the same probability
when tested on the integer tallies. The only discarded inputs are infinite genealogies. -/
theorem forestAverage_square_test (p : CriticalOffspring) {n : ℕ} (Q : Finset (Site 5)) (b e : Site 5)
    (x : Fin n → Site 5) (P : Prop → ℝ≥0∞ → Prop)
    (hm : MeasurableSet {T | P (∀ i, T i ∈ avoids b e (x i)) (forestSquare x Q T)}) :
    forestAverage p Q b e (List.ofFn x) (fun s ↦ if P (s.clear=true) (ENNReal.ofReal (‖tallyVector s‖^2)) then 1 else 0) =
      forestLaw p n {T | P (∀ i, T i ∈ avoids b e (x i)) (forestSquare x Q T)} := by
  rw [forestAverage_ofFn,← lintegral_indicator_one hm]
  apply lintegral_congr_ae
  filter_upwards [finite_forest_ae p n] with T ht
  rw [tally_square_eq Q b e x T ht]
  simp only [tally_sum_clear,mem_univ,forall_true_left,treeTally,decide_eq_true_eq,
    Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply]

/-- The indicator of survival with a strict lower bound on the total norm, including
the already processed occupation v from this round. -/
def tailTest {Q : Finset (Site 5)} (h : ℝ) (v s : Tally Q) : ℝ≥0∞ :=
  if s.clear=true ∧ h < ‖tallyVector (v+s)‖ then 1 else 0

/-- The restart test on the selected trees. The flag records that their initial
crossing mass reached one, and v contains their previously processed visits. -/
def roundTest {Q : Finset (Site 5)} (u : ℝ) (flag : Prop) (v s : Tally Q) : ℝ≥0∞ :=
  if u ≤ ‖tallyVector (v+s)‖ ∨ (flag ∧ s.clear=true) then 1 else 0

/-- The actual strict forest-hole event is the zero-initial-tally tail test. -/
theorem forestHole_eq_average (p : CriticalOffspring) {n : ℕ} (x : Fin n → Site 5) (z b e : Site 5)
    (r t : ℝ) (h : 0 ≤ t*r^3) :
    forestLaw p n (forestHole x z b e r t) = forestAverage p (latticeCube z r) b e (List.ofFn x) (tailTest (t*r^3) 0) := by
  let P (c : Prop) (s : ℝ≥0∞) := c ∧ ENNReal.ofReal ((t*r^3)^2) < s
  have he := forestAverage_square_test p (latticeCube z r) b e x P (measurableSet_forestHole x z b e r t)
  refine he.symm.trans ?_
  congr 1
  funext s
  simp only [P,tailTest,zero_add,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _),sq_lt_sq₀ h (norm_nonneg _)]

/-- At a new round the actual selected forest has restart probability at most one half. -/
theorem forestAverage_round_le_half (p : CriticalOffspring) : ∃ A : ℝ, 0 < A ∧
    ∀ (xs : List (Site 5)) (z b e : Site 5) (r : ℝ), 1 ≤ r → (lattice 5).Adj b e →
      b ∈ latticeCube z r → e ∈ latticeCube z r → let M := (xs.map (bondHit p b e)).sum
      M ≤ 2 → forestAverage p (latticeCube z r) b e xs (roundTest (A*r^3) (1 ≤ M) 0) ≤ ENNReal.ofReal (1/2) := by
  obtain ⟨A,hA,hhalf⟩ := forest_round_restart_le_half p
  refine ⟨A,hA,fun xs z b e r hr hbe hb he ↦ ?_⟩
  intro M hM
  let Q := latticeCube z r
  have hu : 0 ≤ A*r^3 := by positivity
  have hsum : (∑ i, bondHit p b e (xs.get i)) = M := by
    dsimp only [M]
    conv_rhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
    rfl
  let P (c : Prop) (s : ℝ≥0∞) := ENNReal.ofReal ((A*r^3)^2) ≤ s ∨ (1 ≤ M ∧ c)
  have hset : {T | P (∀ i, T i ∈ avoids b e (xs.get i)) (forestSquare xs.get Q T)} =
      restartEvent p xs.get z b e r A := by ext T; simp [P,restartEvent,Q,M]
  have hm : MeasurableSet {T | P (∀ i, T i ∈ avoids b e (xs.get i)) (forestSquare xs.get Q T)} :=
    hset ▸ measurableSet_restartEvent p xs.get z b e r A
  have h := forestAverage_square_test p Q b e xs.get P hm
  have ha := hhalf xs.get z b e r hr hbe hb he (hsum.trans_le hM)
  change forestLaw p xs.length (restartEvent p xs.get z b e r A) ≤ _ at ha
  rw [hset,List.ofFn_get] at h
  apply le_trans _ ha
  rw [← h]
  apply le_of_eq
  congr 1
  funext s
  simp only [roundTest,P,zero_add,ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),sq_le_sq₀ hu (norm_nonneg _)]

end BRW.Simplified.Exploration
