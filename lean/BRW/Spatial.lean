module

public import BranchingProcess.Field
public import LatticeProb.Walk.Infinite

@[expose] public section

/-! Spatial embedding of an ordered genealogy and its simple trace (paper, §1).
The incoming edge of a nonroot address is indexed by that address. The unused
direction at the empty address allows a single product law on all addresses.
The terminal count at the end of the file is the one in §3.1. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ}

abbrev StepField (d : ℕ) := List ℕ → Dir d

/-- Independent copies of the uniform signed-coordinate direction. -/
noncomputable def edgeStepLaw (d : ℕ) [NeZero d] : Measure (StepField d) :=
  BranchingProcess.fieldMeasure (stepLaw d)

instance (d : ℕ) [NeZero d] : IsProbabilityMeasure (edgeStepLaw d) :=
  inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure (ι := List ℕ) (stepLaw d)))

theorem edgeSteps_independent [NeZero d] :
    iIndepFun (fun (w : List ℕ) (δ : StepField d) => δ w) (edgeStepLaw d) :=
  BranchingProcess.coord_iIndepFun (stepLaw d)

theorem edgeStep_mass [NeZero d] (w : List ℕ) (a : Dir d) :
    edgeStepLaw d {δ | δ w = a} = (((2 * d : ℕ) : ℝ≥0∞))⁻¹ :=
  (BranchingProcess.coord_law (stepLaw d) w (MeasurableSet.singleton a)).trans
    (stepLaw_singleton d a)

/-- Sum along the unique ancestral path, started at an arbitrary site. -/
def position (origin : Site d) (δ : StepField d) (w : List ℕ) : Site d :=
  List.reverseRecOn (motive := fun _ => Site d) w origin
    (fun parent j site => site + dirVec (δ (parent ++ [j])))

@[simp] theorem position_nil (origin : Site d) (δ : StepField d) :
    position origin δ [] = origin := by simp [position]

@[simp] theorem position_child (origin : Site d) (δ : StepField d) (w : List ℕ) (j : ℕ) :
    position origin δ (w ++ [j]) = position origin δ w + dirVec (δ (w ++ [j])) := by
  simp [position]

theorem measurable_position (origin : Site d) (w : List ℕ) :
    Measurable (fun δ : StepField d => position origin δ w) := by
  induction w using List.reverseRecOn with
  | nil => simpa only [position_nil] using (measurable_const : Measurable (fun _ : StepField d => origin))
  | append_singleton w j ih =>
    simp only [position_child]
    exact ih.add ((measurable_of_countable (f := dirVec (d := d))).comp (measurable_pi_apply _))

theorem position_child_adj (origin : Site d) (δ : StepField d) (w : List ℕ) (j : ℕ) :
    (lattice d).Adj (position origin δ w) (position origin δ (w ++ [j])) := by
  rw [position_child]
  obtain ⟨i, b⟩ := δ (w ++ [j])
  cases b
  · exact ⟨i, Or.inr (by simp [dirVec_eq_neg_unit])⟩
  · exact ⟨i, Or.inl (by simp [dirVec_eq_unit])⟩

variable (T : Set (List ℕ)) (S : List ℕ → Site d)

/-- Sites visited by the particles in the genealogy. -/
def traceSites : Set (Site d) := S '' T

/-- The incoming edge of the child address traverses the unordered bond with ends x and y. -/
def Traverses (w : List ℕ) (x y : Site d) : Prop :=
  w ≠ [] ∧ w ∈ T ∧ w.dropLast ∈ T ∧
    ((S w.dropLast = x ∧ S w = y) ∨ (S w.dropLast = y ∧ S w = x))

theorem traverses_symm {w : List ℕ} {x y : Site d} (h : Traverses T S w x y) :
    Traverses T S w y x := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.symm⟩

theorem traverses_adj (origin : Site d) (δ : StepField d) {w : List ℕ} {x y : Site d}
    (h : Traverses T (position origin δ) w x y) : (lattice d).Adj x y := by
  induction w using List.reverseRecOn with
  | nil => exact (h.1 rfl).elim
  | append_singleton w j _ =>
    have ha := position_child_adj origin δ w j
    obtain hxy | hyx := h.2.2.2
    · simpa only [← hxy.1, ← hxy.2, List.dropLast_concat] using ha
    · simpa only [← hyx.1, ← hyx.2, List.dropLast_concat] using ha.symm

/-- A graph on fixed lattice coordinates, including isolated unvisited sites. -/
def ambientTrace : SimpleGraph (Site d) where
  Adj x y := (lattice d).Adj x y ∧ ∃ w, Traverses T S w x y
  symm := ⟨fun _ _ ⟨hxy, w, hw⟩ => ⟨hxy.symm, w, traverses_symm T S hw⟩⟩
  loopless := ⟨fun x h => (lattice d).loopless.irrefl x h.1⟩

theorem ambientTrace_le_lattice : ambientTrace T S ≤ lattice d := fun _ _ h => h.1

theorem ambientTrace_adj_iff (origin : Site d) (δ : StepField d) {x y : Site d} :
    (ambientTrace T (position origin δ)).Adj x y ↔
      ∃ w, Traverses T (position origin δ) w x y :=
  ⟨And.right, fun ⟨w, h⟩ => ⟨traverses_adj T origin δ h, w, h⟩⟩

/-- The paper's simple graph H, whose vertex type contains only visited sites. -/
def traceGraph : SimpleGraph (traceSites T S) := (ambientTrace T S).induce (traceSites T S)

/-- Counting with values in the extended nonnegative reals preserves infinite local times. -/
noncomputable def localTime (x : Site d) : ℝ≥0∞ := by
  classical
  exact ∑' w : List ℕ, if w ∈ T ∧ S w = x then 1 else 0

theorem localTime_pos_iff (x : Site d) : 0 < localTime T S x ↔ x ∈ traceSites T S := by
  classical
  rw [pos_iff_ne_zero, localTime, Ne, ENNReal.tsum_eq_zero]
  simp [traceSites, Set.mem_image]

/-- The parent always has a terminal. A child carries its own terminal exactly when it is a star. -/
def IsStar (w : List ℕ) : Prop := w = [] ∨ ∃ j : ℕ, w ++ [j] ∈ T

noncomputable def terminalCount (x y : Site d) : ℝ≥0∞ := by
  classical
  exact ∑' w : List ℕ, if Traverses T S w x y then (if IsStar T w then 2 else 1) else 0

/-- Equation (stubs) of §3.1, also valid for infinite trees and infinite local times. -/
theorem terminalCount_le (x y : Site d) :
    terminalCount T S x y ≤ 2 * (localTime T S x + localTime T S y) := by
  classical
  simp only [terminalCount, localTime, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases h : Traverses T S w x y
  · rw [ite_eq_left h]
    rcases h.2.2.2 with hxy | hyx
    · have hy : w ∈ T ∧ S w = y := ⟨h.2.1, hxy.2⟩
      rw [ite_eq_left hy]
      split_ifs <;> norm_num
    · have hx : w ∈ T ∧ S w = x := ⟨h.2.1, hyx.2⟩
      rw [ite_eq_left hx]
      split_ifs <;> norm_num
  · simp [h]

end BRW
