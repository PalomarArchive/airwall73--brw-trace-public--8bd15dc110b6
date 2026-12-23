module

public import BRW.SimplifiedBushLaw
public import BRW.SimplifiedSpineAvoidance
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Applying a uniform ordinary-forest bound to the actual side bushes in
§5.2. All first steps to side children are sampled only once. -/

noncomputable section
open LatticeProb MeasureTheory Finset Filter
open scoped Classical ENNReal

namespace BRW.Simplified
open Five
open BRW.Five (SideIndex ForestSample KestenFields readKesten readSpine markFieldLaw spineDirectionLaw
  sampledSpine prefixIndices sideSubtree avoids)
open private readField_preserving readKesten_preserving sampledSpine_eq measurable_sampledSpine
  sideSubtree_avoids measurableSet_avoids measurableSet_missingBond from BRW.ProofEmptyBondOccupation

/-- The complete ordinary tree at a side-child index, including the label
of its incoming step. -/
def sideTree (q : KestenFields) (i : SideIndex) : Ord.Sample 5 := (q.2.2.1 i,q.2.2.2 i)

/-- The starting site of the selected side child after its actual incoming step. -/
def sideStart (q : KestenFields) (i : SideIndex) : Site 5 := sampledSpine 0 q.2.1 i.1 + dirVec ((sideTree q i).2 [])

/-- Total visits at w of the complete side trees attached before spine time N. -/
def sideVisits (N : ℕ) (q : KestenFields) (w : Site 5) : ℝ≥0∞ :=
  ∑ i ∈ prefixIndices q.1 N, Ord.visits (sideStart q i) w (sideTree q i)

/-- The data of each individual side tree is a measurable coordinate. -/
theorem measurable_sideTree (i : SideIndex) : Measurable (fun q ↦ sideTree q i) :=
  (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)).comp
    (measurable_snd.comp measurable_snd)

/-- The starting sites include both the random spine position and the
entrance direction. -/
theorem measurable_sideStart (i : SideIndex) : Measurable (fun q ↦ sideStart q i) :=
  ((measurable_pi_apply i.1).comp ((measurable_sampledSpine 0).comp (measurable_fst.comp measurable_snd))).add
    ((measurable_of_countable dirVec).comp ((measurable_pi_apply []).comp (measurable_snd.comp (measurable_sideTree i))))

/-- Whether a named side-child index has been selected by time N depends
measurably on the marked family at its spine parent. -/
theorem measurable_mem_prefix (N : ℕ) (i : SideIndex) :
    MeasurableSet {q : KestenFields | i ∈ prefixIndices q.1 N} := by
  simp only [prefixIndices,mem_sigma,mem_range,Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    ((measurable_of_countable (fun m : MarkedFamily ↦ m.1-1)).comp ((measurable_pi_apply i.1).comp measurable_fst)))

/-- The total at a site is measurable, including the random number of
selected side children. -/
theorem measurable_sideVisits (N : ℕ) (w : Site 5) : Measurable (fun q ↦ sideVisits N q w) := by
  have hv (i : SideIndex) : Measurable (fun q ↦ Ord.visits (sideStart q i) w (sideTree q i)) :=
    (measurable_from_prod_countable_right (f := fun u : Site 5 × Ord.Sample 5 ↦ Ord.visits u.1 w u.2)
      (fun x ↦ Ord.measurable_visits x w)).comp ((measurable_sideStart i).prodMk (measurable_sideTree i))
  let g (i : SideIndex) (q : KestenFields) : ℝ≥0∞ :=
    if i ∈ prefixIndices q.1 N then Ord.visits (sideStart q i) w (sideTree q i) else 0
  have hg (i : SideIndex) : Measurable (g i) :=
    Measurable.ite (measurable_mem_prefix N i) (hv i) measurable_const
  have he (q : KestenFields) : (∑' i, g i q) = sideVisits N q w := by
    rw [tsum_eq_sum (s := prefixIndices q.1 N) (fun i hi ↦ ite_eq_right hi)]
    exact sum_congr rfl fun i hi ↦ ite_eq_left hi
  rw [← funext he]
  exact Measurable.tsum hg

/-- The complete forest attached before a fixed spine time avoids the
specified bond and has unusually large occupation. -/
def sidePrefixHole (N : ℕ) (z b e : Site 5) (r t : ℝ) : Set KestenFields :=
  {q | (∀ i ∈ prefixIndices q.1 N, sideTree q i ∈ avoids b e (sideStart q i)) ∧
    ENNReal.ofReal ((t*r^3)^2) < ∑ w ∈ latticeCube z r, (sideVisits N q w)^2}

/-- Membership of the finite prefix hole event is measurable in the marked
families, spine directions and the two side-tree fields. -/
theorem measurableSet_sidePrefixHole (N : ℕ) (z b e : Site 5) (r t : ℝ) :
    MeasurableSet (sidePrefixHole N z b e r t) := by
  have ha (i : SideIndex) : MeasurableSet {q | sideTree q i ∈ avoids b e (sideStart q i)} := by
    apply Measurable.setOf
    exact (measurable_from_prod_countable_right (f := fun u : Site 5 × Ord.Sample 5 ↦ u.2 ∈ avoids b e u.1)
      (fun x ↦ measurableSet_setOfPred.mp (measurableSet_avoids b e x))).comp ((measurable_sideStart i).prodMk (measurable_sideTree i))
  simp only [sidePrefixHole,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ (measurable_mem_prefix N i).himp (ha i)).inter (measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun w _ ↦ (measurable_sideVisits N w).pow_const 2))

/-- Restriction of the iid side-tree fields to any injectively indexed finite
list gives the finite independent ordinary forest law. -/
theorem selectedBushes_preserving (p : CriticalOffspring) {n : ℕ} (f : Fin n → SideIndex) (hf : Function.Injective f) :
    MeasurePreserving (fun X : ForestSample SideIndex ↦ fun i ↦ (X.1 (f i),X.2 (f i)))
      ((BranchingProcess.fieldMeasure (ordinaryLaw p)).prod (BranchingProcess.fieldMeasure (edgeStepLaw 5)))
      (forestLaw p n) := by
  have hh := (readField_preserving (ordinaryLaw p) f hf).prod (readField_preserving (edgeStepLaw 5) f hf)
  have hg := (measurePreserving_arrowProdEquivProdArrow OffspringField (StepField 5) (Fin n)
    (fun _ ↦ ordinaryLaw p) (fun _ ↦ edgeStepLaw 5)).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  unfold forestLaw
  simp only [BranchingProcess.fieldMeasure,Measure.infinitePi_eq_pi] at hh ⊢
  exact hg.comp hh

open private forestProbability from BRW.ProofEmptyBondOccupation in
/-- Conditional on the marked spine and its own positions, a uniform tail
for arbitrary ordinary forests bounds the genuine first N bushes. -/
theorem sidePrefix_probability (p : CriticalOffspring) (N : ℕ) (z b e : Site 5) (r t : ℝ) (a : ℝ≥0∞)
    (h : ∀ n (y : Fin n → Site 5), BRW.Simplified.forestLaw p n (forestHole y z b e r t) ≤ a) :
    spatialLaw p 5 (readKesten ⁻¹' sidePrefixHole N z b e r t) ≤ a := by
  let A := sidePrefixHole N z b e r t
  let ν : Measure (ForestSample SideIndex) := (BranchingProcess.fieldMeasure (ordinaryLaw p)).prod
    (BranchingProcess.fieldMeasure (edgeStepLaw 5))
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hm := measurableSet_sidePrefixHole N z b e r t
  rw [(readKesten_preserving p).measure_preimage hm.nullMeasurableSet,Measure.prod_apply hm]
  apply le_trans (b := ∫⁻ _, a ∂markFieldLaw p) _ (by simp)
  apply lintegral_mono; intro m
  change (spineDirectionLaw.prod ν) (Prod.mk m ⁻¹' sidePrefixHole N z b e r t) ≤ a
  rw [Measure.prod_apply (measurable_prodMk_left (x := m) hm)]
  apply le_trans (b := ∫⁻ _, a ∂spineDirectionLaw) _ (by simp)
  apply lintegral_mono; intro δ
  let S := prefixIndices m N
  let f (i : Fin S.card) : SideIndex := (S.equivFin.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  let x (i : Fin S.card) := sampledSpine 0 δ (f i).1
  let B := {T : Fin S.card → Ord.Sample 5 | T ∈ forestHole (fun i ↦ x i+dirVec ((T i).2 [])) z b e r t}
  have hB : MeasurableSet B := by
    have hD : Measurable (fun T : Fin S.card → Ord.Sample 5 ↦ fun i ↦ (T i).2 []) := Measurable.of_eval fun i ↦
      (measurable_pi_apply []).comp (measurable_snd.comp (measurable_pi_apply i))
    let dirs (T : Fin S.card → Ord.Sample 5) := fun i ↦ (T i).2 []
    have he : B = ⋃ d : Fin S.card → Dir 5, (dirs ⁻¹' {d}) ∩
        forestHole (fun i ↦ x i+dirVec (d i)) z b e r t := by
      ext T
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun ht ↦ ⟨dirs T,rfl,ht⟩,fun ⟨_,rfl,ht⟩ ↦ ht⟩
    rw [he]
    exact MeasurableSet.iUnion fun d ↦ (hD (measurableSet_singleton d)).inter
      (measurableSet_forestHole (fun i ↦ x i+dirVec (d i)) z b e r t)
  let read (X : ForestSample SideIndex) := fun i ↦ (X.1 (f i),X.2 (f i))
  change ν {X | (m,δ,X) ∈ A} ≤ a
  apply (measure_mono (t := read ⁻¹' B) ?_).trans
  · rw [(selectedBushes_preserving p f hf).measure_preimage hB.nullMeasurableSet]
    exact forestHole_with_entrances p x z b e r t a (h _)
  · intro X ht
    refine ⟨fun i ↦ ht.1 _ (S.equivFin.symm i).property,?_⟩
    apply ht.2.trans_eq
    apply sum_congr rfl; intro w _
    rw [sideVisits,← sum_coe_sort]
    apply congrArg (fun v : ℝ≥0∞ ↦ v^2)
    exact (S.equivFin.symm.sum_comp (fun i : S ↦ Ord.visits (sideStart (m,δ,X) i.val) w (sideTree (m,δ,X) i.val))).symm

/-- Uniform control for deterministic finite forests passes to all side
bushes of the original infinite tree, intersected with avoidance by its
entire simple trace. -/
theorem allSideBushes_probability (p : CriticalOffspring) (z b e : Site 5) (r t : ℝ) (a : ℝ≥0∞)
    (h : ∀ n (y : Fin n → Site 5), forestLaw p n (forestHole y z b e r t) ≤ a) :
    spatialLaw p 5 {ω | ¬ presentBond 0 ω b e ∧ ENNReal.ofReal ((t*r^3)^2) <
      ⨆ N, ∑ w ∈ latticeCube z r, (sideVisits N (readKesten ω) w)^2} ≤ a := by
  let E (N : ℕ) := {ω : SpatialSample 5 | ¬ presentBond 0 ω b e ∧ ENNReal.ofReal ((t*r^3)^2) <
    ∑ w ∈ latticeCube z r, (sideVisits N (readKesten ω) w)^2}
  have hmono : Monotone E := by
    intro n m hnm ω hh
    refine ⟨hh.1,hh.2.trans_le (sum_le_sum fun w _ ↦ pow_le_pow_left' (sum_le_sum_of_subset ?_) 2)⟩
    intro i hi; exact mem_sigma.mpr ⟨range_mono hnm (mem_sigma.mp hi).1,(mem_sigma.mp hi).2⟩
  have hbnd (N : ℕ) : spatialLaw p 5 (E N) ≤ a := by
    apply le_trans (measure_mono (t := readKesten ⁻¹' sidePrefixHole N z b e r t) ?_) (sidePrefix_probability p N z b e r t a h)
    rintro ω ⟨hm,hv⟩
    refine ⟨fun i hi ↦ ?_,hv⟩
    have h' := (sideSubtree_avoids b e 0 ω hm i (mem_range.mp (mem_sigma.mp hi).2)).2
    change sideSubtree ω i ∈ avoids b e (sampledSpine 0 (readSpine ω.1.1 ω.2) i.1 + dirVec ((sideSubtree ω i).2 []))
    rwa [sampledSpine_eq]
  rw [show {ω : SpatialSample 5 | ¬ presentBond 0 ω b e ∧ ENNReal.ofReal ((t*r^3)^2) <
      ⨆ N, ∑ w ∈ latticeCube z r, (sideVisits N (readKesten ω) w)^2} = ⋃ N, E N by
    ext ω; simp only [E,Set.mem_ofPred_eq,Set.mem_iUnion,lt_iSup_iff,exists_and_left]]
  exact hmono.measure_iUnion.le.trans (iSup_le hbnd)

end BRW.Simplified
