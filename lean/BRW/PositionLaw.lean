module

public import BRW.Spatial
public import BRW.OccupationKernel

@[expose] public section

/-! The spatial position at each fixed address has the lattice-walk marginal.
The incoming edge of a child is independent of all the displacements on
the path to its parent. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ}

/-- Nonroot addresses on the ancestral path, each indexing an incoming edge. -/
private def branchEdges (w : List ℕ) : Finset (List ℕ) :=
  List.reverseRecOn w ∅ fun a j t => insert (a ++ [j]) t

private theorem branchEdges_length {a w : List ℕ} (ha : a ∈ branchEdges w) :
    a.length ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [branchEdges] at ha
  | append_singleton w j ih =>
    simp only [branchEdges, List.reverseRecOn_concat, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact le_rfl
    · have h := ih ha
      simpa using Nat.le_succ_of_le h

private theorem child_notMem_branchEdges (w : List ℕ) (j : ℕ) :
    w ++ [j] ∉ branchEdges w := by
  intro h
  simpa using branchEdges_length h

private theorem position_eq_branch_sum (y : Site d) (δ : StepField d) (w : List ℕ) :
    position y δ w = y + ∑ a ∈ branchEdges w, dirVec (δ a) := by
  induction w using List.reverseRecOn with
  | nil => simp [branchEdges]
  | append_singleton w j ih =>
    have he : branchEdges (w ++ [j]) = insert (w ++ [j]) (branchEdges w) := by
      simp [branchEdges]
    rw [position_child, ih, he, Finset.sum_insert (child_notMem_branchEdges w j)]
    abel

/-- The fresh child edge is independent of the parent's position. -/
theorem position_indep_childStep [NeZero d] (y : Site d) (w : List ℕ) (j : ℕ) :
    IndepFun (fun δ : StepField d => position y δ w)
      (fun δ => dirVec (δ (w ++ [j]))) (edgeStepLaw d) := by
  let f := fun a (δ : StepField d) => dirVec (δ a)
  have hmeas : ∀ a, Measurable (f a) := fun a =>
    (measurable_of_countable dirVec).comp (measurable_pi_apply a)
  have hind : iIndepFun f (edgeStepLaw d) :=
    edgeSteps_independent.comp (fun _ => dirVec) (fun _ => measurable_of_countable _)
  have h := (hind.indepFun_finsetSum_of_notMem hmeas (child_notMem_branchEdges w j)).comp
    (measurable_const_add y) measurable_id
  convert h using 1
  · funext δ
    simp [position_eq_branch_sum, Finset.sum_apply, f]
  · rfl

/-- The unconditional position at address `w` has the `w.length`-step
marginal of simple random walk on the lattice, including at the root. -/
theorem position_mass_eq [NeZero d] (y v : Site d) (w : List ℕ) :
    edgeStepLaw d {δ | position y δ w = v} = srwMass w.length y v := by
  induction w using List.reverseRecOn generalizing v with
  | nil => by_cases h : y = v <;> simp [srwMass, h]
  | append_singleton w j ih =>
    let A (z : Site d) : Set (StepField d) :=
      {δ | position y δ w = z} ∩ {δ | z + dirVec (δ (w ++ [j])) = v}
    have hA : {δ | position y δ (w ++ [j]) = v} = ⋃ z, A z := by
      ext δ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Set.mem_inter_iff, position_child]
      constructor
      · exact fun h => ⟨_, rfl, h⟩
      · rintro ⟨z, rfl, h⟩
        exact h
    have hd : Pairwise (Function.onFun Disjoint A) := by
      intro z z' hne
      exact Set.disjoint_left.mpr fun _ hz hz' => hne (hz.1.symm.trans hz'.1)
    have hm : ∀ z, MeasurableSet (A z) := fun z =>
      ((measurable_position y w) (MeasurableSet.singleton z)).inter
        ((measurable_pi_apply (X := fun _ : List ℕ => Dir d) (w ++ [j]))
          (Set.to_countable {a : Dir d | z + dirVec a = v}).measurableSet)
    rw [hA, measure_iUnion hd hm]
    simp only [List.length_append, List.length_singleton, srwMass]
    refine tsum_congr fun z => ?_
    have hi := (position_indep_childStep y w j).measure_inter_preimage_eq_mul
      {z} {t | z + t = v} (MeasurableSet.singleton z) (Set.to_countable _).measurableSet
    calc
      edgeStepLaw d (A z) =
          edgeStepLaw d {δ | position y δ w = z} *
            edgeStepLaw d {δ | z + dirVec (δ (w ++ [j])) = v} := hi
      _ = srwMass w.length y z * srwStep z v := by
        rw [ih]
        congr 1
        exact BranchingProcess.coord_law (stepLaw d) (w ++ [j])
          ((Set.to_countable {a : Dir d | z + dirVec a = v}).measurableSet)

end BRW
