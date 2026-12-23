module

public import BRW.SimplifiedStoppedDimer
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! The ordinary stopping integral at a chosen entrance equals the sum of
the finite plane-configuration masses in (w). The unused directions and the
entire fields below an exit are integrated out. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
open BRW.Recurrence.PlaneCutPrefix (specified)
open private field_mass from BRW.RecurrencePlanePrefixDensity
variable {d : ℕ} [NeZero d]

/-- A stopped cylinder is a product of two finite coordinate restrictions. -/
theorem stoppedCylinder_eq {L : Type*} [Fintype L] {V : Finset (List ℕ)} {g : L → List ℕ}
    (c : StoppedFields d V g) :
    stoppedCylinder c = specified V (fun w ↦ if h : w∈V then c.1 ⟨w,h⟩ else 0) ×ˢ
      specified (stoppedSteps V g) (fun w ↦ if h : w∈stoppedSteps V g then c.2 ⟨w,h⟩ else default) := by
  ext X
  simp +contextual [stoppedCylinder,specified,Set.mem_pi,Subtype.forall]

/-- Measurability of each full labelled stopped configuration cylinder. -/
theorem measurableSet_stoppedCylinder {L : Type*} [Fintype L] {V : Finset (List ℕ)} {g : L → List ℕ}
    (c : StoppedFields d V g) : MeasurableSet (stoppedCylinder c) := by
  rw [stoppedCylinder_eq]
  exact (MeasurableSet.pi (finite_toSet _).countable (fun _ _ ↦ measurableSet_singleton _)).prod
    (MeasurableSet.pi (finite_toSet _).countable (fun _ _ ↦ measurableSet_singleton _))

/-- Exact probability of a finite configuration. Each incoming child step is sampled once. -/
theorem stoppedCylinder_mass (p : CriticalOffspring) {L : Type*} [Fintype L] {V : Finset (List ℕ)}
    {g : L → List ℕ} (c : StoppedFields d V g) :
    Ord.law p d (stoppedCylinder c) =
      ((2*(d:ℝ≥0∞))⁻¹)^(stoppedSteps V g).card * ∏ w : V, p.μ (c.1 w) := by
  rw [stoppedCylinder_eq,Ord.law,Measure.prod_prod,ordinaryLaw,edgeStepLaw,field_mass,field_mass]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),stepLaw_singleton,prod_const]
  rw [mul_comm]
  congr 1
  · norm_cast
  · rw [← prod_attach]
    apply prod_congr rfl
    intro w _
    rw [dite_eq_left w.property]

/-- For a realized configuration the sampled directions are the internal
edges and the labelled exits. This gives the exponent |c|+|I|−2 of (w). -/
theorem stoppedSteps_card {a : Site d} {port : ℕ → Port a} {I : Finset ℕ} {j : ℕ} (hj : j∈I)
    {g : (I.erase j) → List ℕ} {V : Finset (List ℕ)} {c : StoppedFields d V g} (hc : Realized port I j g V c) :
    (stoppedSteps V g).card = V.card+I.card-2 := by
  obtain ⟨X,_,hV,hinj,hex,_⟩ := hc
  have hroot : []∈V := by change ([] : List ℕ)∈(↑V : Set (List ℕ)); rw [← hV]; exact root_interior (port j).inside_mem _
  have hd : Disjoint (V.erase []) (univ.image g) := by
    apply disjoint_left.mpr
    intro w hw he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    have hm : g i ∈ interior a (port j).inside X := by rw [hV]; exact mem_of_mem_erase hw
    have hx : g i ∈ exits a (port j).inside X := hex ▸ Set.mem_range_self i
    exact hx.2.2.1 (hm.2 _ (by simp))
  rw [stoppedSteps,card_union_of_disjoint hd,card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have := card_erase_add_one hroot
  have := card_erase_add_one hj
  omega

/-- At fixed entrance and exit assignment, the compatible cylinders partition
the event, pointwise on every finite ordinary genealogy. -/
theorem fits_partition {a : Site d} (port : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : (I.erase j) → List ℕ) (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) :
    (if Fits port I j g X then (1:ℝ≥0∞) else 0) =
      ∑' V : Finset (List ℕ), ∑' c : StoppedFields d V g,
        if Realized port I j g V c ∧ X ∈ stoppedCylinder c then 1 else 0 := by
  by_cases h : Fits port I j g X
  · let S := (hf.subset (show interior a (port j).inside X ⊆ _ from fun _ hi ↦ hi.1)).toFinset
    have hS : interior a (port j).inside X = (S : Set _) := by simp [S]
    let f : StoppedFields d S g := (fun w ↦ X.1 w,fun w ↦ X.2 w)
    have hx : X ∈ stoppedCylinder f := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
    have hr : Realized port I j g S f := ⟨X,hx,hS,h⟩
    rw [ite_eq_left h,tsum_eq_single S]
    · rw [tsum_eq_single f,ite_eq_left ⟨hr,hx⟩]
      intro c hc
      apply ite_eq_right
      rintro ⟨_,hy⟩
      exact hc (Prod.ext (funext fun w ↦ (hy.1 w).symm) (funext fun w ↦ (hy.2 w).symm))
    · intro V hn
      apply ENNReal.tsum_eq_zero.mpr
      intro c
      apply ite_eq_right
      rintro ⟨hc,hy⟩
      exact hn (coe_injective ((realized_cylinder hc hy).1.symm.trans hS))
  · rw [ite_eq_right h]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro V
    apply ENNReal.tsum_eq_zero.mpr
    intro c
    exact ite_eq_right fun ⟨hc,hy⟩ ↦ h (realized_cylinder hc hy).2

/-- Formula (w) on the rooted plane representatives of the actual stopped
dimer, for every fixed entrance. Exit labellings are counted individually. -/
theorem rootedWeight_configuration_sum (p : CriticalOffspring) {a : Site d} (port : ℕ → Port a)
    (I : Finset ℕ) (j : ℕ) (hj : j∈I) :
    rootedWeight p port I j = ∑' g : (I.erase j) → List ℕ, ∑' V : Finset (List ℕ), ∑' c : StoppedFields d V g,
      if Realized port I j g V c then ((2*(d:ℝ≥0∞))⁻¹)^(V.card+I.card-2) * ∏ w : V, p.μ (c.1 w) else 0 := by
  let f (g : (I.erase j) → List ℕ) (V : Finset (List ℕ)) (c : StoppedFields d V g) (X : Ord.Sample d) : ℝ≥0∞ :=
    if Realized port I j g V c ∧ X ∈ stoppedCylinder c then 1 else 0
  have hm g V c : Measurable (f g V c) :=
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_stoppedCylinder c)) measurable_const measurable_const
  have hf : ∀ᵐ X ∂Ord.law p d, (ordinaryTree X.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  rw [rootedWeight,ite_eq_right (nonempty_iff_ne_empty.mp ⟨_,hj⟩)]
  calc
    _ = ∫⁻ X, ∑' g, ∑' V, ∑' c, f g V c X ∂Ord.law p d := by
      apply lintegral_congr_ae
      filter_upwards [hf] with X hX
      exact tsum_congr fun g ↦ fits_partition port I j g X hX
    _ = _ := by
      rw [lintegral_tsum (fun g ↦ (Measurable.tsum fun V ↦ Measurable.tsum (hm g V)).aemeasurable)]
      apply tsum_congr; intro g
      rw [lintegral_tsum (fun V ↦ (Measurable.tsum (hm g V)).aemeasurable)]
      apply tsum_congr; intro V
      rw [lintegral_tsum (fun c ↦ (hm g V c).aemeasurable)]
      apply tsum_congr; intro c
      by_cases hc : Realized port I j g V c
      · rw [ite_eq_left hc,← stoppedSteps_card hj hc,← stoppedCylinder_mass]
        simpa [f,hc,Set.indicator_apply] using lintegral_indicator_one (μ := Ord.law p d) (measurableSet_stoppedCylinder c)
      · simp [f,hc]

end BRW.Simplified.Dimer
