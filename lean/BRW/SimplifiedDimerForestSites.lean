module

public import BRW.SimplifiedDimerForestDensity
public import BRW.SimplifiedDimerVacancy
public import BRW.SimplifiedDimerPublicLaw

@[expose] public section

/-! Spatial attachment sites and names for the finite marked-forest count.
Giving the entrance of each specified child the reverse of its parent's
exit locates its particles in the original embedding, at every depth. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Every particle address inside a chosen exit subtree is an actual descendant in the original genealogy, and conversely. -/
theorem branchTrees_particle {I : Finset ℕ} (g : ↥I → List ℕ) (X : Ord.Sample d) (i : ↥I) (hl : g i∈ordinaryTree X.1) (w : List ℕ) :
    w∈ordinaryTree (branchTrees g X i).1 ↔ g i++w∈ordinaryTree X.1 := by
  induction w using List.reverseRecOn with
  | nil => simp [hl]
  | append_singleton u k ih => simp only [← List.append_assoc,child_mem_ordinaryTree,ih]; rfl

/-- A prescribed port in a compatible stopped tree anchors every particle of its attached subtree at its actual physical site. -/
theorem branchTrees_position {a : Site d} (P : ℕ → Port a) (I : Finset ℕ) (j : ℕ) (g : ↥(I.erase j) → List ℕ)
    (X : Ord.Sample d) (hx : Fits P I j g X) (i : ↥(I.erase j)) (w : List ℕ) :
    position (P i).outside (branchTrees g X i).2 w = position (P j).inside X.2 (g i++w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using (hx.2.2 i).2.symm
  | append_singleton u k ih => simp only [← List.append_assoc,position_child,ih]; simp [branchTrees,branchStep]

/-- A prescribed child enters at the opposite end of the parent's own physical exit; a vacancy introduces no further colony. -/
def BranchShape.accepts {a : Site d} (v : Port a) (hd : 2≤d) : BranchShape d → Prop
  | .vacant => True
  | .colony T j _ _ => (tablePort hd T j).inside=v.outside ∧ (tablePort hd T j).outside=v.inside

/-- Physical consistency throughout a finite labelled shape, down to its last colony. -/
def BranchShape.compatible (hd : 2≤d) : BranchShape d → Prop
  | .vacant => True
  | .colony T _ _ children => ∀ i, (children i).accepts (tablePort hd T i) hd ∧ (children i).compatible hd

/-- Restricting independent particle names to distinct actual colony representatives gives product Lebesgue measure on the named simplex for that assignment. -/
theorem named_simplex_mass {n : ℕ} (key : Fin n → List ℕ) (hk : Function.Injective key)
    {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    nameLaw (List ℕ) {f | (fun i ↦ f (key i))∈B ∧ StrictMono (fun i ↦ f (key i))} =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v}) := by
  have hm : MeasurableSet {v : Fin n → Name | StrictMono v} := by
    change MeasurableSet {v : Fin n → Name | ∀ i j : Fin n, i<j → v i < v j}
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ (volume : Measure Name)) hk
  have he := congrArg (fun μ : Measure (Fin n → Name) ↦ μ (B ∩ {v | StrictMono v})) h
  have heval : Measurable (fun (f : List ℕ → Name) (i : Fin n) ↦ f (key i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (key i)
  rw [Measure.map_apply heval (hB.inter hm),Measure.infinitePi_eq_pi (fun _ : Fin n ↦ (volume : Measure Name))] at he
  exact he

end BRW.Simplified.Dimer
