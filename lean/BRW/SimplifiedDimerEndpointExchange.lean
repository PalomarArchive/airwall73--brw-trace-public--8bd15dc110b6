module

public import BRW.SimplifiedDimerEndpointProbability
public import BRW.SimplifiedDimerTreeRejoin

@[expose] public section

/-! Exchange of genuine endpoint probabilities on a prescribed family of
named reconnection shapes, before summing over the residual forests. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- A named endpoint shape on a declared finite list of tables and marks,
including a hidden exit separated from the root by a real intercolony edge. -/
structure EndpointDiagram (hd : 2≤d) (z r : Site d) (δ : Dir d) (T : Fin n → Table d) (J : Fin n → Finset ℕ) where
  shape : BranchShape d
  normalized : shape.normalized
  consistent : shape.compatible hd
  gap : shape.Gaps
  only_gap : ∀ j, j=gap
  separated : 2 ≤ shape.gapDepth gap
  starts : shape.startsAt hd 0
  exit_bond : shape.gapBond hd (r,0) gap=(z,z+dirVec δ)
  order : Fin n ≃ shape.Nodes
  tables : ∀ i, shape.tableAt (order i)=T i
  marks : ∀ i, shape.marksAt (order i)=J i

/-- Probability of an original endpoint carrying this complete list in sorted name order, with Lebesgue density given by the marked configuration product. -/
theorem EndpointDiagram.probability (p : CriticalOffspring) {hd : 2≤d} {z r : Site d} {δ : Dir d}
    {T : Fin n → Table d} {J : Fin n → Finset ℕ} (D : EndpointDiagram hd z r δ T J) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (D.shape.namedShapeEvent hd D.gap δ D.order B) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {names | StrictMono names}) *
      (2*(d:ℝ≥0∞)*∏ i, markedFactor p hd (T i) (J i)) := by
  rw [marked_endpoint_probability p hd D.shape D.normalized D.consistent D.gap D.only_gap D.separated δ z r D.starts D.exit_bond D.order hB]
  let _ : Fintype D.shape.Nodes := Fintype.ofFinite _
  rw [(D.shape.node_products p hd).1,← D.order.prod_comp (fun i ↦ markedFactor p hd (D.shape.tableAt i) (D.shape.marksAt i))]
  simp only [D.tables,D.marks]

/-- Original endpoint probabilities are unchanged by uniformly resampling the physical joining bond in any specified family of reconnected labelled diagrams. Each test can select a different measurable set of full name vectors for each candidate bond. -/
theorem endpoint_diagram_exchange (p : CriticalOffspring) (hd : 2≤d) (z r : Site d) (δ : Dir d) (T : Fin n → Table d)
    (hT : ∀ i, base (T i).1=(T i).1) (J : Fin n → Finset ℕ) (hJ : ∀ i, J i⊆(T i).2.1) (A : Finset (Fin n))
    (D : (q : BoundaryJoin T A) → EndpointDiagram hd z r δ (rejoinedTable T hT q) J)
    (B : BoundaryJoin T A → Set (Fin n → Name)) (hB : ∀ q, MeasurableSet (B q)) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    let event := fun (q e : BoundaryJoin T A) ↦ (D q).shape.namedShapeEvent hd (D q).gap δ (D q).order (B e)
    (∑ q, μ (event q q)) = ∑ q : BoundaryJoin T A, (Fintype.card (BoundaryJoin T A) : ℝ≥0∞)⁻¹ * ∑ e, μ (event q e) := by
  dsimp only
  simp_rw [fun q e ↦ (D q).probability p (hB e)]
  let M := (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*∏ i, markedFactor p hd (T i) (J i)
  have eq (q : BoundaryJoin T A) : 2*(d:ℝ≥0∞)*(∏ i, markedFactor p hd (rejoinedTable T hT q i) (J i))=M := rejoinedMass_eq p hd T hT J hJ q
  simp_rw [eq]
  rcases isEmpty_or_nonempty (BoundaryJoin T A) with h | h
  · let _ := h; simp
  · let _ := h
    let N : ℝ≥0∞ := Fintype.card (BoundaryJoin T A)
    have hn : N≠0 := by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero (α := BoundaryJoin T A))
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _=N*(N⁻¹*_)
    rw [← mul_assoc,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul]

end BRW.Simplified.Dimer
