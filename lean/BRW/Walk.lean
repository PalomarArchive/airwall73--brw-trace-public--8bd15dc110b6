module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

@[expose] public section

/-! Simple random walk after fixing the graph. The finite set supplied at each
vertex is its set of distinct neighbours. An isolated vertex holds. -/

namespace BRW

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {V : Type*}

noncomputable def neighborStep (neighbors : V → Finset V) (x : V) : PMF V :=
  if h : (neighbors x).Nonempty then PMF.uniformOfFinset (neighbors x) h else PMF.pure x

theorem neighborStep_apply_of_mem (neighbors : V → Finset V) {x y : V}
    (hy : y ∈ neighbors x) : neighborStep neighbors x y = ((neighbors x).card : ℝ≥0∞)⁻¹ := by
  have hn : (neighbors x).Nonempty := ⟨y, hy⟩
  rw [neighborStep, dite_eq_left hn]
  exact PMF.uniformOfFinset_apply_of_mem hn hy

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

noncomputable def neighborKernel (neighbors : V → Finset V) : Kernel V V :=
  Kernel.ofFunOfCountable fun x => (neighborStep neighbors x).toMeasure

instance (neighbors : V → Finset V) : IsMarkovKernel (neighborKernel neighbors) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (neighborStep neighbors x).toMeasure)⟩

/-- Given the history through time `n`, the walk takes one uniform step from
its last site. -/
noncomputable def walkTransition (neighbors : V → Finset V) (n : ℕ) :
    Kernel (↥(Finset.Iic n) → V) V :=
  (neighborKernel neighbors).comap
    (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (X := fun _ : ↥(Finset.Iic n) => V) _)

instance (neighbors : V → Finset V) (n : ℕ) : IsMarkovKernel (walkTransition neighbors n) := by
  unfold walkTransition
  infer_instance

/-- The full trajectory law of the walk started at `o`. -/
noncomputable def walkLaw (neighbors : V → Finset V) (o : V) : Measure (ℕ → V) :=
  Kernel.trajMeasure (X := fun _ => V) (Measure.dirac o) (walkTransition neighbors)

instance (neighbors : V → Finset V) (o : V) : IsProbabilityMeasure (walkLaw neighbors o) := by
  unfold walkLaw
  infer_instance

/-- The path visits its starting site at arbitrarily late integer times. -/
def returnsInfinitelyOften (o : V) : Set (ℕ → V) :=
  {w | ∀ n : ℕ, ∃ m ≥ n, w m = o}

omit [Countable V] in
theorem measurableSet_returnsInfinitelyOften (o : V) : MeasurableSet (returnsInfinitelyOften o) := by
  change MeasurableSet {w : ℕ → V | ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ w m = o}
  simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  by_cases h : n ≤ m
  · have he : {w : ℕ → V | n ≤ m} = Set.univ := Set.eq_univ_of_forall fun _ => h
    rw [he, Set.univ_inter]
    exact (measurable_pi_apply (X := fun _ : ℕ => V) m) (MeasurableSet.singleton o)
  · simp [h]

end BRW
