module

public import BRW.SimplifiedForestFrontier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! The selection and particle-by-particle stopping rules in the finite
forest argument of Lemma 5.2. Addresses refer to the original forest. -/

noncomputable section
open LatticeProb
open scoped Classical

namespace BRW.Simplified.Exploration
open private ordinaryBondAvoidance_mem_Icc from BRW.ProofEmptyBondOccupation

/-- Number of particles taken in list order until the accumulated hitting
mass reaches one or the list is exhausted. -/
def batchLength {α : Type*} (w : α → ℝ) (s : ℝ) : List α → ℕ
  | [] => 0
  | x :: xs => if 1 ≤ s then 0 else (batchLength w (s+w x) xs)+1

/-- The first batch has mass at most two, and has reached one whenever
there is a remaining particle. This includes repeated starting sites. -/
theorem batchLength_mass {α : Type*} (w : α → ℝ) (hw : ∀ x, w x ≤ 1) (xs : List α)
    (s : ℝ) (hs : s ≤ 2) :
    let k := batchLength w s xs
    let total := s + ((xs.take k).map w).sum
    total ≤ 2 ∧ (xs.drop k ≠ [] → 1 ≤ total) := by
  induction xs generalizing s with
  | nil => simp [batchLength,hs]
  | cons x xs ih =>
    by_cases h : 1 ≤ s
    · simp [batchLength,h,hs]
    · have h' := ih (s+w x) (by linarith [hw x])
      simpa only [batchLength,ite_eq_right h,List.take_succ_cons,List.map_cons,List.sum_cons,
        List.drop_succ_cons,add_assoc] using h'

/-- An address and its already observed entrance site. -/
abbrev Located (n : ℕ) := Address n × Site 5

/-- The actual selected list in the forest, indexed by its length. The
number and order of particles in the list may depend on the past. -/
def batchSize (p : CriticalOffspring) {n : ℕ} (b e : Site 5) (qs : List (Located n)) : ℕ :=
  batchLength (fun q : Located n ↦ bondHit p b e q.2) 0 qs

/-- The real hitting probabilities of the selected particles satisfy both
mass constraints used by the conditional one-half bound. -/
theorem batchSize_mass (p : CriticalOffspring) {n : ℕ} (b e : Site 5) (qs : List (Located n)) :
    let k := batchSize p b e qs
    let M := ((qs.take k).map (fun q ↦ bondHit p b e q.2)).sum
    M ≤ 2 ∧ (qs.drop k ≠ [] → 1 ≤ M) := by
  simpa only [zero_add,batchSize] using batchLength_mass (fun q : Located n ↦ bondHit p b e q.2)
    (fun q ↦ sub_le_self _ (ordinaryBondAvoidance_mem_Icc p b e q.2).1) qs 0 (by norm_num)

/-- Reveal a single degree and just the steps from this particle to its
children. The returned entries retain their original addresses and positions. -/
def childrenAt {n : ℕ} (T : Fin n → Ord.Sample 5) (q : Located n) : List (Located n) :=
  (List.range ((T q.1.1).1 q.1.2)).map fun j ↦
    let v := q.1.2 ++ [j]
    ((q.1.1,v),q.2+dirVec ((T q.1.1).2 v))

/-- The box visit contributed by a single examined particle. -/
def visitAt (Q : Finset (Site 5)) (x : Site 5) : EuclideanSpace ℝ Q :=
  if h : x ∈ Q then EuclideanSpace.single ⟨x,h⟩ 1 else 0

/-- One visit increases the Euclidean norm by at most one, including
when the examined particle is outside the box. -/
theorem norm_visitAt_le (Q : Finset (Site 5)) (x : Site 5) : ‖visitAt Q x‖ ≤ 1 := by
  by_cases h : x ∈ Q <;> simp [visitAt,h]

/-- One round viewed after a finite number of inspections. The first
component counts visits in the box, the next list contains still-unexamined
particles of the selected trees, and the flag records a crossing of the
specified bond. The other, unselected trees are never inspected. -/
def runRound {n : ℕ} (T : Fin n → Ord.Sample 5) (Q : Finset (Site 5)) (b e : Site 5)
    (u : ℝ) : ℕ → EuclideanSpace ℝ Q → List (Located n) →
      EuclideanSpace ℝ Q × List (Located n) × Bool
  | 0, v, qs => (v,qs,false)
  | _+1, v, [] => (v,[],false)
  | k+1, v, q::qs =>
    if u ≤ ‖v‖ then (v,q::qs,false) else
      let kids := childrenAt T q
      let v' := v + visitAt Q q.2
      if kids.any (fun a ↦ decide ((q.2=b ∧ a.2=e) ∨ (q.2=e ∧ a.2=b)))
      then (v',qs++kids,true)
      else runRound T Q b e u k v' (qs++kids)

/-- The paper's one-visit overshoot bound holds for every finite horizon
of the actual search on the original fields, also on a round stopped by a hit. -/
theorem runRound_norm_le {n : ℕ} (T : Fin n → Ord.Sample 5) (Q : Finset (Site 5)) (b e : Site 5)
    (u : ℝ) (k : ℕ) (v : EuclideanSpace ℝ Q) (qs : List (Located n)) (hv : ‖v‖ ≤ u+1) :
    ‖(runRound T Q b e u k v qs).1‖ ≤ u+1 := by
  induction k generalizing v qs with
  | zero => exact hv
  | succ k ih =>
    cases qs with
    | nil => exact hv
    | cons q qs =>
      simp only [runRound]
      split_ifs with h _
      · exact hv
      · exact (norm_add_le _ _).trans (add_le_add (le_of_not_ge h) (norm_visitAt_le Q q.2))
      · exact ih _ _ ((norm_add_le _ _).trans (add_le_add (le_of_not_ge h) (norm_visitAt_le Q q.2)))

/-- The total norm on a concatenation of completed rounds is at most the
number of rounds times the one-round cap. -/
theorem norm_rounds_le {Q : Finset (Site 5)} (vs : List (EuclideanSpace ℝ Q)) (u : ℝ)
    (h : ∀ v ∈ vs, ‖v‖ ≤ u+1) : ‖vs.sum‖ ≤ (vs.length : ℝ)*(u+1) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (by linarith [h v (by simp),ih (fun w hw ↦ h w (by simp [hw]))])

end BRW.Simplified.Exploration
