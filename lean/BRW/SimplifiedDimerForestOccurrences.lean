module

public import BRW.SimplifiedDimerForestSites

@[expose] public section

/-! Individual labelled occurrences in the two-ordinary-tree count.
Each colony retains the address of its actual entrance particle, so its
independent name can be read in the same ordinary sample. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The colonies of a prescribed finite shape, with one root and all recursively attached colonies. -/
def BranchShape.Nodes : BranchShape d → Type
  | .vacant => Empty
  | .colony _ _ _ ch => Option ((i : _) × (ch i).Nodes)

/-- A choice of actual labelled stopped configurations at all colonies in one prescribed shape. -/
def BranchShape.Assignment (hd : 2≤d) : BranchShape d → Type
  | .vacant => Unit
  | .colony T j _ ch => {x : LocalConfig T j // Realized (tablePort hd T) T.2.1 j x.1 x.2.1 x.2.2} × ((i : _) → (ch i).Assignment hd)

/-- There are countably many full assignments, including all permutations of exits that use the same physical bond. -/
instance BranchShape.countableAssignment (hd : 2≤d) (s : BranchShape d) : Countable (s.Assignment hd) := by
  induction s with
  | vacant => exact inferInstanceAs (Countable Unit)
  | colony T j J ch ih =>
    let _ (i) := ih i
    dsimp only [Assignment]; infer_instance

/-- Each shape has finitely many colonies available to receive a name. -/
instance BranchShape.finiteNodes (s : BranchShape d) : Finite s.Nodes := by
  induction s with
  | vacant => exact inferInstanceAs (Finite Empty)
  | colony T j J ch ih =>
    let _ (i) := ih i
    dsimp only [Nodes]; infer_instance

/-- The address of the entrance particle of each colony in a full choice of the interiors of a rooted shape. -/
def BranchShape.nodeKey (hd : 2≤d) : (s : BranchShape d) → s.Assignment hd → s.Nodes → List ℕ
  | .vacant,_,i => nomatch i
  | .colony _ _ _ _,_,none => []
  | .colony _ _ _ ch,a,some ⟨i,u⟩ => a.1.val.1 i ++ (ch i).nodeKey hd (a.2 i) u

/-- No two colonies in an assignment use the same name coordinate, including inside distinct subtrees at repeated physical exits. -/
theorem BranchShape.nodeKey_injective (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) : Function.Injective (s.nodeKey hd a) := by
  induction s with
  | vacant => intro x; exact Empty.elim x
  | colony T j J ch ih =>
    obtain ⟨X,_,_,hf⟩ := a.1.property
    have hne (i : ↥(T.2.1.erase j.val)) : a.1.val.1 i≠[] := (show a.1.val.1 i∈exits T.1 ((tablePort hd T) j).inside X from hf.2.1 ▸ Set.mem_range_self i).1
    intro u v
    cases u with
    | none =>
      cases v with
      | none => intro _; rfl
      | some v =>
        rintro h
        exact (hne v.1 (List.append_eq_nil_iff.mp (show _++_= ([] : List ℕ) from h.symm)).1).elim
    | some u =>
      cases v with
      | none => intro h; exact (hne u.1 (List.append_eq_nil_iff.mp (show _++_= ([] : List ℕ) from h)).1).elim
      | some v =>
        rcases u with ⟨i,u⟩; rcases v with ⟨k,v⟩
        intro h
        have eq := exit_descendants_injective hf (a₁ := (i,(ch i).nodeKey hd (a.2 i) u)) (a₂ := (k,(ch k).nodeKey hd (a.2 k) v)) h
        obtain rfl := congrArg Prod.fst eq
        exact congrArg (fun w ↦ some (Sigma.mk i w)) (ih i _ (congrArg Prod.snd eq))

/-- Read all the prescribed stopped cylinders on one original ordinary input, multiplying their actual marking probabilities. -/
def BranchShape.occurrence (p : CriticalOffspring) (hd : 2≤d) : (s : BranchShape d) → s.Assignment hd → Ord.Sample d → ℝ≥0∞
  | .vacant,_ => fun _ ↦ 1
  | .colony T _ J ch,a => (stoppedCylinder a.1.val.2.2).indicator (fun X ↦ tableMarkMeasure p hd T {J.val} *
      ∏ i, (ch i).occurrence p hd (a.2 i) (branchTrees a.1.val.1 X i))

/-- Each complete assignment has a measurable marked occurrence weight on the actual tree. -/
theorem BranchShape.measurable_occurrence (p : CriticalOffspring) (hd : 2≤d) (s : BranchShape d) (a : s.Assignment hd) :
    Measurable (s.occurrence p hd a) := by
  induction s with
  | vacant => exact measurable_const
  | colony T j J ch ih =>
    exact (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ (ih i (a.2 i)).comp
      ((measurable_pi_apply i).comp (measurable_branchTrees a.1.val.1)))).indicator (measurableSet_stoppedCylinder _)

/-- A dependent product of countable configuration sums over any finite port inventory. -/
theorem tsum_port_assignments {L : Type} [Fintype L] (A : L → Type) (f : ∀ i, A i → ℝ≥0∞) :
    ∑' x : ∀ i, A i, ∏ i, f i (x i) = ∏ i, ∑' u, f i u := by
  let e := (Fintype.equivFin L).symm
  rw [← (Equiv.piCongrLeft A e).tsum_eq]
  conv_lhs =>
    arg 1; intro x
    rw [← Equiv.prod_comp e]
    simp only [Equiv.piCongrLeft_apply_apply]
  rw [tsum_configuration_product]
  exact Equiv.prod_comp e (fun i ↦ ∑' u, f i u)

/-- Summing all recognizable occurrences on the same ordinary field gives its recursive marked configuration count pointwise. -/
theorem BranchShape.sum_occurrence (p : CriticalOffspring) (hd : 2≤d) (s : BranchShape d) (X : Ord.Sample d) :
    ∑' a, s.occurrence p hd a X=s.score p hd X := by
  induction s generalizing X with
  | vacant => change (∑' _ : Unit, (1 : ℝ≥0∞)) = 1; simp [tsum_fintype]
  | colony T j J ch ih =>
    let good (x : LocalConfig T j) := Realized (tablePort hd T) T.2.1 j x.1 x.2.1 x.2.2
    change (∑' a : {x // good x} × ((i : _) → (ch i).Assignment hd), _) = _
    rw [ENNReal.tsum_prod']
    let F (x : LocalConfig T j) := (stoppedCylinder x.2.2).indicator (fun Y ↦ tableMarkMeasure p hd T {J.val} *
      ∏ i, (ch i).score p hd (branchTrees x.1 Y i)) X
    have inner (x : {x // good x}) :
        ∑' (y : (i : _) → (ch i).Assignment hd), (BranchShape.colony T j J ch).occurrence p hd (x,y) X = F x.val := by
      by_cases h : X∈stoppedCylinder x.val.2.2
      · simp only [occurrence,F,Set.indicator_of_mem h,ENNReal.tsum_mul_left]
        rw [tsum_port_assignments (fun i ↦ (ch i).Assignment hd) (fun i a ↦ (ch i).occurrence p hd a (branchTrees x.val.1 X i))]
        simp_rw [ih]
      · simp [occurrence,F,h]
    simp_rw [inner]
    exact _root_.tsum_subtype {x | good x} F

end BRW.Simplified.Dimer
