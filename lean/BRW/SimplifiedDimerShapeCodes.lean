module

public import BRW.SimplifiedDimerRankedPartition

@[expose] public section

/-! A countable discrete index for all finite marked colony shapes. The
index retains the table, entrance, marks and every separately labelled
child, including children on the same physical bond. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The maximum depth of any row in the complete marked shape. -/
def BranchShape.height : BranchShape d → ℕ
  | .vacant => 0
  | .colony _ _ _ ch => (univ.sup (fun i ↦ (ch i).height))+1

/-- A finite-depth encoding of a marked shape, allowing every physical port table in that dimension. -/
def ShapeLayer (d : ℕ) [NeZero d] : ℕ → Type
  | 0 => Unit
  | k+1 => Option ((T : Table d) × (j : ↥T.2.1) × ↥T.2.1.powerset × (↥(T.2.1.erase j.val) → ShapeLayer d k))

/-- Each bounded-depth full marked inventory has a countable code. -/
instance countableShapeLayer (k : ℕ) : Countable (ShapeLayer d k) := by
  induction k with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ k ih =>
    let _ := ih
    dsimp only [ShapeLayer]; infer_instance

/-- Decode a bounded-depth shape, preserving every entrance and every mark bit. -/
def readShape : (k : ℕ) → ShapeLayer d k → BranchShape d
  | 0,_ => .vacant
  | _+1,none => .vacant
  | k+1,some ⟨T,j,J,ch⟩ => .colony T j J (fun i ↦ readShape k (ch i))

/-- Every shape is represented at every depth at least as large as its tree height. -/
theorem BranchShape.represented_layer (S : BranchShape d) (k : ℕ) (hk : S.height≤k) :
    ∃ code : ShapeLayer d k, readShape k code=S := by
  induction S generalizing k with
  | vacant => cases k with | zero => exact ⟨(),rfl⟩ | succ k => exact ⟨none,rfl⟩
  | colony T j J ch ih =>
    cases k with
    | zero => simp [height] at hk
    | succ k =>
      have bound : univ.sup (fun i ↦ (ch i).height)≤k := Nat.le_of_succ_le_succ hk
      choose data eq using fun i ↦ ih i k ((le_sup (mem_univ i)).trans bound)
      exact ⟨some ⟨T,j,J,data⟩,congrArg (BranchShape.colony T j J) (funext eq)⟩

/-- All finite normalized or unnormalized marked shapes on physical dimers form a countable family. -/
instance countableBranchShape : Countable (BranchShape d) :=
  Function.Surjective.countable (f := fun u : (k : ℕ) × ShapeLayer d k ↦ readShape u.1 u.2)
    (fun S ↦ by obtain ⟨a,h⟩ := S.represented_layer S.height le_rfl; exact ⟨⟨S.height,a⟩,h⟩)

end BRW.Simplified.Dimer
