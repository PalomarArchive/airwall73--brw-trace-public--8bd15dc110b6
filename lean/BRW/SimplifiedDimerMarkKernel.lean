module

public import BRW.SimplifiedDimerInventoryCode
public import BRW.SimplifiedDimerEntrance

@[expose] public section

/-! Jointly measurable marks on the sampled Kesten dimer tree. Independent
coordinates are indexed by a representative and its possible finite port
table. Conditional on the tree, one coordinate is read for each colony. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal NNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Uniform positive marking parameter supplied by Lemma 6.1. -/
def epsilon (p : CriticalOffspring) (d : ℕ) [NeZero d] : ℝ≥0 := (coefficients (d := d) p).choose

/-- Coefficients for one port prescription, chosen simultaneously for all its finite subsets. -/
def portCoefficient (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) : Finset ℕ → ℝ≥0 :=
  ((coefficients (d := d) p).choose_spec.2 a port).choose

/-- Positivity and normalization of the coefficients used in the actual mark kernel. -/
theorem portCoefficient_spec (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) :
    0 < portCoefficient p port I ∧ weight p port I = ∑ J ∈ I.powerset, markMass (epsilon p d) (portCoefficient p port) I J :=
  ((coefficients (d := d) p).choose_spec.2 a port).choose_spec I

/-- Total prescription extending the rows of a finite physical inventory. -/
def tablePort (hd : 2≤d) (T : Table d) (i : ℕ) : Port T.1 :=
  if h : i∈T.2.1 then T.2.2 ⟨i,h⟩ else defaultPort hd _

/-- Local marking PMF on subsets of a prescribed table, using the genuine stopped weights. -/
def tableMarkLaw (p : CriticalOffspring) (hd : 2≤d) (T : Table d) : PMF T.2.1.powerset := by
  let I := T.2.1
  let P := tablePort hd T
  let m := markMass (epsilon p d) (portCoefficient p P) I
  have hs : weight p P I=∑ J ∈ I.powerset, m J := (portCoefficient_spec p P I).2
  have hpos : 0 < weight p P I := by
    rw [hs]
    exact (show (0:ℝ≥0∞) < m I by simpa [m,markMass] using (portCoefficient_spec p P I).1).trans_le
      (single_le_sum (fun _ _ ↦ zero_le) (mem_powerset.mpr Finset.Subset.rfl))
  refine PMF.ofFintype (fun J ↦ m J.val / weight p P I) ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_coe_sort]
  change (∑ i ∈ I.powerset,m i)*(weight p P I)⁻¹=1
  rw [← hs]
  exact ENNReal.mul_inv_cancel hpos.ne' (weight_ne_top p P I)

/-- The common mark space records subsets of numerical labels, allowing the table to vary with the tree. -/
def tableMarkMeasure (p : CriticalOffspring) (hd : 2≤d) (T : Table d) : Measure (Finset ℕ) :=
  (tableMarkLaw p hd T).toMeasure.map Subtype.val

/-- Each table mark law has total mass one. -/
instance tableMarkProbability (p : CriticalOffspring) (hd : 2≤d) (T : Table d) :
    IsProbabilityMeasure (tableMarkMeasure p hd T) := (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

/-- Singleton probability for a physical subset, including the zero mass of invalid subsets. -/
theorem tableMarkMeasure_atom (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (J : Finset ℕ) :
    tableMarkMeasure p hd T {J} = if h : J⊆T.2.1 then tableMarkLaw p hd T ⟨J,mem_powerset.mpr h⟩ else 0 := by
  rw [tableMarkMeasure,Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
  by_cases h : J⊆T.2.1
  · rw [dite_eq_left h,show Subtype.val ⁻¹' {J} = { (⟨J,mem_powerset.mpr h⟩ : ↥T.2.1.powerset) } by ext K; exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩]
    exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  · rw [dite_eq_right h,show (Subtype.val ⁻¹' {J} : Set ↥T.2.1.powerset)=∅ by
      apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨K,hK⟩ (rfl : K=J); exact h (mem_powerset.mp hK)]
    exact measure_empty

/-- The measure indexed by a representative and a table supplies independent mark draws for every possible local record. -/
def seedLaw (p : CriticalOffspring) (hd : 2≤d) : Measure ((List ℕ × Table d) → Finset ℕ) :=
  Measure.infinitePi fun q ↦ tableMarkMeasure p hd q.2

/-- Draw the mark set at a word by reading the seed corresponding to its measured physical table. -/
def sampleMarks (hd : 2≤d) (ω : SpatialSample d) (U : (List ℕ × Table d) → Finset ℕ) (r : List ℕ) : Finset ℕ :=
  U (r,readTable hd ω r)

/-- The mark field is jointly measurable in the original random tree and its independent seeds. -/
theorem measurable_sampleMarks (hd : 2≤d) : Measurable (fun Z : SpatialSample d × ((List ℕ × Table d) → Finset ℕ) ↦
    sampleMarks hd Z.1 Z.2) := by
  apply Measurable.of_eval; intro r
  exact (measurable_from_prod_countable_right (f := fun z : Table d × ((List ℕ × Table d) → Finset ℕ) ↦ z.2 (r,z.1))
    (fun T ↦ measurable_pi_apply (r,T))).comp (((measurable_readTable hd r).comp measurable_fst).prodMk measurable_snd)

/-- Given the realized tree, the marks at all its actual colonies have the product of the prescribed table laws. -/
theorem colony_marks_law (p : CriticalOffspring) (hd : 2≤d) (ω : SpatialSample d) :
    (seedLaw p hd).map (fun U C ↦ sampleMarks hd ω U (colonyKey 0 ω C)) =
      Measure.infinitePi (fun C : Colony 0 ω ↦ tableMarkMeasure p hd (readTable hd ω (colonyKey 0 ω C))) :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun q : List ℕ × Table d ↦ tableMarkMeasure p hd q.2)
    (f := fun C : Colony 0 ω ↦ (colonyKey 0 ω C,readTable hd ω (colonyKey 0 ω C)))
    (fun _ _ h ↦ colonyKey_injective 0 ω (congrArg Prod.fst h))

/-- At an actual inventory the conditional singleton mass agrees with the incidence marking law on its own fibre. -/
theorem table_matches_inventory (p : CriticalOffspring) (hd : 2≤d) {ω : SpatialSample d} {C} (L : Inventory ω C)
    (J : L.labels.powerset) :
    let T : Table d := ⟨colonyBase 0 ω C,L.labels,fun i ↦ (L.incidence i).port hd⟩
    let P := L.portAt hd
    tableMarkMeasure p hd T {J.val} = L.markLaw hd p (epsilon p d) (portCoefficient p P)
      (portCoefficient_spec p P L.labels).1 (portCoefficient_spec p P L.labels).2 J := by
  dsimp only
  rw [tableMarkMeasure_atom,dite_eq_left (mem_powerset.mp J.property)]
  simp only [tableMarkLaw,Inventory.markLaw,PMF.ofFintype_apply]
  have he : tablePort hd ⟨colonyBase 0 ω C,L.labels,fun i ↦ (L.incidence i).port hd⟩=L.portAt hd := by
    funext i; by_cases h : i∈L.labels <;> simp [tablePort,Inventory.portAt,h]
  rw [he]

/-- The product conditional law is the manuscript's inventory law on almost every original tree. -/
theorem actual_mark_cylinder (p : CriticalOffspring) (hd : 4<d) :
    ∀ᵐ ω ∂spatialLaw p d, ∃ L : ∀ C, Inventory ω C, ∀ (S : Finset (Colony 0 ω)) (J : ∀ C, ↥(L C).labels.powerset),
      (seedLaw p (by omega : 2≤d)) {U | ∀ C ∈ S, sampleMarks (by omega) ω U (colonyKey 0 ω C)=(J C).val} =
        ∏ C ∈ S, (L C).markLaw (by omega) p (epsilon p d) (portCoefficient p ((L C).portAt (by omega)))
          (portCoefficient_spec p _ _).1 (portCoefficient_spec p _ _).2 (J C) := by
  have hd' : 2≤d := by omega
  filter_upwards [finite_dimer_fibres p hd (0 : Site d)] with ω hω
  have hall (C : Colony 0 ω) := by
    let _ := finite_incidences (hω.1 C)
    exact actual_table hd' C
  choose L hkeys htable using hall
  refine ⟨L,fun S J ↦ ?_⟩
  let A := Set.pi (S : Set _) (fun C ↦ {(J C).val})
  have hm : MeasurableSet A := .pi S.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have h := congrArg (fun μ : Measure (Colony 0 ω → Finset ℕ) ↦ μ A) (colony_marks_law p hd' ω)
  have hm' : Measurable (fun (U : (List ℕ × Table d) → Finset ℕ) C ↦ sampleMarks hd' ω U (colonyKey 0 ω C)) :=
    Measurable.of_eval fun C ↦ measurable_pi_apply (colonyKey 0 ω C,readTable hd' ω (colonyKey 0 ω C))
  rw [Measure.map_apply hm' hm] at h
  dsimp only [A] at h
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)] at h
  refine h.trans (prod_congr rfl fun C _ ↦ ?_)
  rw [htable C]
  exact table_matches_inventory p hd' (L C) (J C)

end BRW.Simplified.Dimer
