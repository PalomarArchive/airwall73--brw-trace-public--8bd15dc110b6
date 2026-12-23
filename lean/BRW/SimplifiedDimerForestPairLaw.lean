module

public import BRW.SimplifiedDimerForestProbability
public import BRW.SimplifiedDimerEndpointExchange

@[expose] public section

/-! The finite high-dimensional pairing on specified full named forest
diagrams and their physical reconnecting bonds. Both sides are probabilities
in the native experiments, including the two formal incidences. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d]

/-- A prescribed pair of complete ordinary marked shapes, one rooted in each piece, on a common sorted list. -/
structure ForestDiagram (hd : 2≤d) (x y : Site d) (T : Fin n → Table d) (J : Fin n → Finset ℕ) where
  left : BranchShape d
  right : BranchShape d
  left_closed : IsEmpty left.Gaps
  right_closed : IsEmpty right.Gaps
  left_normal : left.normalized
  right_normal : right.normalized
  left_consistent : left.compatible hd
  right_consistent : right.compatible hd
  left_site : left.startsAt hd x
  right_site : right.startsAt hd y
  order : Fin n ≃ left.Nodes ⊕ right.Nodes
  tables : ∀ i, Sum.elim left.tableAt right.tableAt (order i)=T i
  marks : ∀ i, Sum.elim left.marksAt right.marksAt (order i)=J i

/-- Actual ordinary forest law used on the right side of the finite high-dimensional pairing. -/
def markedForestLaw (p : CriticalOffspring) (hd : 2≤d) : Measure (ForestDraw d) :=
  (((Ord.law p d).prod (Ord.law p d)).prod (nameLaw (List ℕ))).prod ((seedLaw p hd).prod (seedLaw p hd))

/-- The native probability of a full ordinary forest diagram is its sorted-name simplex mass times its product of marked physical table factors. -/
theorem ForestDiagram.probability (p : CriticalOffspring) {hd : 2≤d} {x y : Site d}
    {T : Fin n → Table d} {J : Fin n → Finset ℕ} (F : ForestDiagram hd x y T J) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    markedForestLaw p hd (markedForestEvent hd F.left F.right F.order B) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v}) * ∏ i, markedFactor p hd (T i) (J i) := by
  rw [markedForestLaw,marked_forest_probability p hd F.left F.right F.left_closed F.right_closed F.left_normal F.right_normal F.left_consistent
    F.right_consistent x y F.left_site F.right_site F.order hB]
  let _ : Fintype F.left.Nodes := Fintype.ofFinite _
  let _ : Fintype F.right.Nodes := Fintype.ofFinite _
  let H (u : F.left.Nodes ⊕ F.right.Nodes) := markedFactor p hd (Sum.elim F.left.tableAt F.right.tableAt u) (Sum.elim F.left.marksAt F.right.marksAt u)
  rw [(F.left.node_products p hd).1,(F.right.node_products p hd).1]
  apply congrArg (_*·)
  calc
    _ = ∏ i, H i := (Fintype.prod_sum_type H).symm
    _ = ∏ i, H (F.order i) := (F.order.prod_comp H).symm
    _ = _ := prod_congr rfl fun i _ ↦ by simp only [H,F.tables,F.marks]

/-- For one physical reconnection with both new incidences unmarked, the genuine marked endpoint event has exactly 2d epsilon squared times the genuine two-tree probability for every Borel set on the entire sorted name vector. -/
theorem endpoint_forest_join_probability (p : CriticalOffspring) (hd : 2≤d) (z r : Site d) (δ : Dir d) (T : Fin n → Table d)
    (hT : ∀ i, base (T i).1=(T i).1) (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) {A : Finset (Fin n)} (q : BoundaryJoin T A)
    (F : ForestDiagram hd 0 z T J) (D : EndpointDiagram hd z r δ (rejoinedTable T hT q) J) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (D.shape.namedShapeEvent hd D.gap δ D.order B) =
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*markedForestLaw p hd (markedForestEvent hd F.left F.right F.order B) := by
  rw [D.probability p hB,F.probability p hB]
  change _ * rejoinedMass p hd T hT J q=_
  rw [rejoinedMass_eq p hd T hT J hJ]; ac_rfl

end BRW.Simplified.Dimer
