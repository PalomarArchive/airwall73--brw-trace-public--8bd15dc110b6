module

public import BRW.SimplifiedDimerBranchLaw
public import BRW.SimplifiedDimerMarkedProduct

@[expose] public section

/-! Finite rooted dimer shapes read recursively on an ordinary spatial tree.
An exit assignment determines which actual independent descendant carries
each next prescribed colony. A vacant child terminates a count without a
restriction on the continuation. Marks are integrated at every specified
colony with its physical port table. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The count of a single marked dimer and prescribed tests on every attached descendant, computed on the original ordinary field. -/
def branchScore (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ↥T.2.1) (J : ↥T.2.1.powerset)
    (F : ↥(T.2.1.erase j.val) → Ord.Sample d → ℝ≥0∞) (X : Ord.Sample d) : ℝ≥0∞ :=
  ∑' x : LocalConfig T j, if Realized (tablePort hd T) T.2.1 j x.1 x.2.1 x.2.2 then
    (stoppedCylinder x.2.2).indicator (fun Y ↦ tableMarkMeasure p hd T {J.val} *
      ∏ i, F i (branchTrees x.1 Y i)) X else 0

/-- A count over all labelled interiors and the actual descendant tests is measurable. -/
theorem measurable_branchScore (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ↥T.2.1) (J : ↥T.2.1.powerset)
    (F : ↥(T.2.1.erase j.val) → Ord.Sample d → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    Measurable (branchScore p hd T j J F) := by
  apply Measurable.tsum; intro x
  by_cases h : Realized (tablePort hd T) T.2.1 j.val x.1 x.2.1 x.2.2
  · simp only [ite_eq_left h]
    exact (measurable_const.mul (Finset.measurable_prod _ (fun i _ ↦ (hF i).comp ((measurable_pi_apply i).comp (measurable_branchTrees x.1))))).indicator
      (measurableSet_stoppedCylinder _)
  · simp only [ite_eq_right h]; exact measurable_const

/-- An arbitrary measurable product test on the original subtrees factors at the actual exits of a marked dimer with its correct local weight. -/
theorem branchScore_integral (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (j : ↥T.2.1) (J : ↥T.2.1.powerset)
    (F : ↥(T.2.1.erase j.val) → Ord.Sample d → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    ∫⁻ X, branchScore p hd T j J F X ∂Ord.law p d =
      markedFactor p hd T J.val * ∏ i, ∫⁻ X, F i X ∂Ord.law p d := by
  let L := ↥(T.2.1.erase j.val)
  let μ := Ord.law p d
  let m := tableMarkMeasure p hd T {J.val}
  let G (Y : L → Ord.Sample d) := ∏ i, F i (Y i)
  have hmG : Measurable G := Finset.measurable_prod _ (fun i _ ↦ (hF i).comp (measurable_pi_apply i))
  have hπ : ∫⁻ Y, G Y ∂Measure.pi (fun _ : L ↦ μ) = ∏ i, ∫⁻ X, F i X ∂μ := by
    rw [← Measure.infinitePi_eq_pi]
    change (∫⁻ Y, ∏ i∈univ, (F i ∘ BranchingProcess.coord i) Y ∂BranchingProcess.fieldMeasure μ)=_
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ ((BranchingProcess.coord_iIndepFun (ι := L) μ).comp F hF)
      (fun i ↦ (hF i).comp (measurable_pi_apply i))]
    exact prod_congr rfl fun i _ ↦ (show MeasurePreserving (BranchingProcess.coord i) (BranchingProcess.fieldMeasure μ) μ from
      ⟨measurable_pi_apply i,BranchingProcess.map_coord _ _⟩).lintegral_comp (hF i)
  let H (x : LocalConfig T j) (X : Ord.Sample d) := if Realized (tablePort hd T) T.2.1 j x.1 x.2.1 x.2.2 then
    (stoppedCylinder x.2.2).indicator (fun Y ↦ m * G (branchTrees x.1 Y)) X else 0
  have hH (x : LocalConfig T j) : Measurable (H x) := by
    by_cases h : Realized (tablePort hd T) T.2.1 j.val x.1 x.2.1 x.2.2
    · simp only [H,ite_eq_left h]
      exact (measurable_const.mul (hmG.comp (measurable_branchTrees x.1))).indicator (measurableSet_stoppedCylinder _)
    · simp only [H,ite_eq_right h]; exact measurable_const
  change (∫⁻ X, ∑' x, H x X ∂μ)=_
  rw [lintegral_tsum (fun x ↦ (hH x).aemeasurable),← local_marked_sum p hd T j.val j.property J.val (mem_powerset.mp J.property),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr; intro x
  by_cases hx : Realized (tablePort hd T) T.2.1 j.val x.1 x.2.1 x.2.2
  · simp only [H,ite_eq_left hx,lintegral_indicator (measurableSet_stoppedCylinder _)]
    have hfactor : (∫⁻ Y, m * G (branchTrees x.1 Y) ∂μ.restrict (stoppedCylinder x.2.2)) =
        m * ∫⁻ Y, G (branchTrees x.1 Y) ∂μ.restrict (stoppedCylinder x.2.2) :=
      lintegral_const_mul m (hmG.comp (measurable_branchTrees x.1))
    have hmap := lintegral_map (μ := μ.restrict (stoppedCylinder x.2.2)) hmG (measurable_branchTrees x.1)
    rw [hfactor,← hmap]
    rw [show (μ.restrict (stoppedCylinder x.2.2)).map (branchTrees x.1)=_ from stopped_branchTrees_law p hx,
      lintegral_smul_measure,smul_eq_mul]
    change m * (Ord.law p d (stoppedCylinder x.2.2) * (∫⁻ Y, G Y ∂Measure.pi (fun _ : L ↦ μ))) = _
    rw [hπ,stoppedCylinder_mass,stoppedSteps_card j.property hx]
    simp only [localConfigMass,ite_eq_left hx,m,μ]
    ac_rfl
  · simp [H,localConfigMass,hx]

/-- Prescribed finite labelled rooted shapes. A vacant exit records its physical port in its parent and leaves the continuation unread. -/
inductive BranchShape (d : ℕ) [NeZero d]
  | vacant
  | colony (T : Table d) (j : ↥T.2.1) (J : ↥T.2.1.powerset) (children : ↥(T.2.1.erase j.val) → BranchShape d)

/-- Count each consistent recursive assignment on the living ordinary genealogy and integrate its specified marks. -/
def BranchShape.score (p : CriticalOffspring) (hd : 2≤d) : BranchShape d → Ord.Sample d → ℝ≥0∞
  | .vacant => fun _ ↦ 1
  | .colony T j J children => branchScore p hd T j J fun i ↦ (children i).score p hd

/-- Product of local marked factors over all the colonies of a prescribed finite shape. -/
def BranchShape.mass (p : CriticalOffspring) (hd : 2≤d) : BranchShape d → ℝ≥0∞
  | .vacant => 1
  | .colony T _ J children => markedFactor p hd T J.val * ∏ i, (children i).mass p hd

/-- The recursive count of every prescribed finite dimer shape is measurable on the original ordinary sample. -/
theorem BranchShape.measurable_score (p : CriticalOffspring) (hd : 2≤d) (s : BranchShape d) : Measurable (s.score p hd) := by
  induction s with
  | vacant => exact measurable_const
  | colony T j J children ih => exact measurable_branchScore p hd T j J _ ih

/-- The expected occurrence count of a fixed rooted labelled shape with its marking probabilities is its exact configuration product. -/
theorem BranchShape.score_integral (p : CriticalOffspring) (hd : 2≤d) (s : BranchShape d) :
    ∫⁻ X, s.score p hd X ∂Ord.law p d = s.mass p hd := by
  induction s with
  | vacant => simp [score,mass]
  | colony T j J children ih =>
    simp only [score,mass,branchScore_integral p hd T j J _ (fun i ↦ (children i).measurable_score p hd),ih]

/-- For two independent ordinary inputs from the entrance sites the actual rooted forest count factors with no empty-slot correction. -/
theorem ordinary_forest_product (p : CriticalOffspring) (hd : 2≤d) (s t : BranchShape d) :
    ∫⁻ X : Ord.Sample d × Ord.Sample d, s.score p hd X.1 * t.score p hd X.2 ∂(Ord.law p d).prod (Ord.law p d) =
      s.mass p hd * t.mass p hd := by
  rw [lintegral_prod_mul (s.measurable_score p hd).aemeasurable (t.measurable_score p hd).aemeasurable,
    s.score_integral,t.score_integral]

end BRW.Simplified.Dimer
