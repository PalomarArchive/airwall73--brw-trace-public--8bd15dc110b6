module

public import BRW.SimplifiedDimerChartPairing
public import BRW.SimplifiedDimerForestPartition

@[expose] public section

/-! One measurable value for the entire sorted name vector on a chart.
A probability identity for all its Borel sets then integrates every
nonnegative measurable score in that same draw. -/

noncomputable section
open LatticeProb MeasureTheory Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer

/-- A measurable family of whole-chart events carrying one jointly read
name vector on its good domain. -/
structure NameReader (Ω α : Type) [MeasurableSpace Ω] [MeasurableSpace α] where
  event : Set α → Set Ω
  measurable_event : ∀ B, MeasurableSet B → MeasurableSet (event B)
  subset_univ : ∀ B, event B⊆event univ
  good : Set Ω
  measurable_good : MeasurableSet good
  one : ∀ y∈good, y∈event univ → ∃ a, ∀ B, y∈event B ↔ a∈B

namespace NameReader
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] (N : NameReader Ω α)

/-- Recover the same joint vector for all tests, using the default only
outside the good realized chart. -/
def value (a₀ : α) (y : Ω) := if h : y∈N.good ∧ y∈N.event univ then (N.one y h.1 h.2).choose else a₀

/-- On a chart, every Borel test reads the one selected vector. -/
theorem value_mem (a₀ : α) (y : Ω) (hg : y∈N.good) (he : y∈N.event univ) (B : Set α) :
    N.value a₀ y∈B ↔ y∈N.event B := by
  rw [value,dite_eq_left ⟨hg,he⟩]; exact ((N.one y hg he).choose_spec B).symm

/-- Measurability follows from testing the whole vector, even when the
shape can have many potential ordered interior assignments. -/
theorem measurable_value (a₀ : α) : Measurable (N.value a₀) := by
  intro B hm
  let G := N.good ∩ N.event univ
  have hg : MeasurableSet G := N.measurable_good.inter (N.measurable_event _ .univ)
  have sets : N.value a₀ ⁻¹' B=(G ∩ N.event B) ∪ (Gᶜ ∩ {y | a₀∈B}) := by
    ext y; by_cases h : y∈G
    · simpa only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,h,true_and,not_true_eq_false,false_and,or_false] using N.value_mem a₀ y h.1 h.2 B
    · simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,h,false_and,not_false_eq_true,true_and,false_or]
      rw [value,dite_eq_right (show ¬(y∈N.good ∧ y∈N.event univ) from h)]
  rw [sets]
  exact (hg.inter (N.measurable_event _ hm)).union (hg.compl.inter (.const _))

/-- The pushforward of the restricted native experiment evaluates a
Borel name event with exactly its original chart probability. -/
theorem push_apply (μ : Measure Ω) (a₀ : α) (valid : ∀ᵐ y ∂μ, y∈N.good) {B : Set α} (hb : MeasurableSet B) :
    ((μ.restrict (N.event univ)).map (N.value a₀)) B=μ (N.event B) := by
  rw [Measure.map_apply (N.measurable_value a₀) hb,Measure.restrict_apply ((N.measurable_value a₀) hb)]
  apply measure_congr; filter_upwards [valid] with y good
  apply propext
  change (N.value a₀ y∈B ∧ y∈N.event univ) ↔ y∈N.event B
  exact ⟨fun h ↦ (N.value_mem a₀ y good h.2 B).mp h.1,fun h ↦ ⟨(N.value_mem a₀ y good (N.subset_univ B h) B).mpr h,N.subset_univ B h⟩⟩

/-- Evaluate a nonnegative functional only when the specified whole
named and marked chart actually occurs. -/
def score (a₀ : α) (g : α → ℝ≥0∞) : Ω → ℝ≥0∞ := (N.event univ).indicator (fun y ↦ g (N.value a₀ y))

/-- A Borel score on a realized original chart is jointly measurable. -/
theorem measurable_score (a₀ : α) {g : α → ℝ≥0∞} (hg : Measurable g) : Measurable (N.score a₀ g) :=
  (hg.comp (N.measurable_value a₀)).indicator (N.measurable_event _ .univ)

/-- A constant density ratio for all chart events gives exactly the
same ratio for arbitrary nonnegative scores of the joint names. -/
theorem compare {Ω' : Type} [MeasurableSpace Ω'] (M : NameReader Ω' α) (μ : Measure Ω) (ν : Measure Ω')
    (a₀ : α) (good : ∀ᵐ y ∂μ, y∈N.good) (good' : ∀ᵐ y ∂ν, y∈M.good) (k : ℝ≥0∞)
    (laws : ∀ B, MeasurableSet B → μ (N.event B)=k*ν (M.event B)) (g : α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, N.score a₀ g y ∂μ)=k*∫⁻ v, M.score a₀ g v ∂ν := by
  have eq : (μ.restrict (N.event univ)).map (N.value a₀)=k • (ν.restrict (M.event univ)).map (M.value a₀) := by
    ext B hb; rw [N.push_apply μ a₀ good hb,Measure.smul_apply,smul_eq_mul,M.push_apply ν a₀ good' hb]; exact laws B hb
  unfold score
  rw [lintegral_indicator (N.measurable_event _ .univ),lintegral_indicator (M.measurable_event _ .univ),
    ←lintegral_map hg (N.measurable_value a₀),eq,lintegral_smul_measure,lintegral_map hg (M.measurable_value a₀),smul_eq_mul]

end NameReader
variable {d : ℕ} [NeZero d] {hd : 2≤d} {x y : Site d}

/-- Distinctness of the countable family of particle names is a Borel event. -/
theorem measurableSet_distinct_names : MeasurableSet {f : List ℕ → Name | Function.Injective f} := by
  change MeasurableSet {f : List ℕ → Name | ∀ a b, f a=f b → a=b}
  simp only [Set.ofPred_forall]
  exact .iInter fun a ↦ .iInter fun b ↦ by
    by_cases h : a=b
    · simp [h]
    · simpa [h,Set.compl_ofPred] using (measurableSet_eq_fun (measurable_pi_apply a : Measurable (fun f : List ℕ → Name ↦ f a)) (measurable_pi_apply b)).compl

/-- Original endpoint chart as a single jointly measurable named observation. -/
def RankedChart.reader (C : RankedChart hd) : NameReader (EndpointDraw d) (Fin C.count → Name) where
  event := C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order
  measurable_event _ := C.shape.measurable_namedShapeEvent hd C.gap _ C.order
  subset_univ _ := fun _ ⟨a,f,_,u,v⟩ ↦ ⟨a,f,Set.mem_univ _,u,v⟩
  good := {Y | Function.Injective Y.2.1}
  measurable_good := (measurable_fst.comp measurable_snd) measurableSet_distinct_names
  one Y good ev := by
    obtain ⟨a,h⟩ := C.one_name_vector Y good ev
    exact ⟨_,h⟩

/-- The ordinary forest uses one marked draw and one vector for all
physical boundary alternatives, including both complete interiors. -/
def RankedForestChart.reader (C : RankedForestChart hd x y) : NameReader (ForestDraw d) (Fin C.count → Name) where
  event := markedForestEvent hd C.left C.right C.order
  measurable_event _ := measurable_markedForestEvent hd C.left C.right C.order
  subset_univ _ := fun _ ⟨a,h,k,_,u,v,w⟩ ↦ ⟨a,h,k,Set.mem_univ _,u,v,w⟩
  good := {Y | Function.Injective Y.1.2}
  measurable_good := (measurable_snd.comp measurable_fst) measurableSet_distinct_names
  one Y inj ev := by
    obtain ⟨a,ha,ka,_,ma,ua,va⟩ := ev
    have start (S : BranchShape d) (x y) (h : S.enteredAt hd x y) : S.startsAt hd x := by cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
    refine ⟨Y.1.2 ∘ forestNameKey hd C.left C.right a ∘ C.order,fun B ↦ ⟨?_,fun h ↦ ⟨a,ha,ka,h,ma,ua,va⟩⟩⟩
    rintro ⟨b,hb,kb,yes,mb,_,_⟩
    have eq := forest_assignment_unique hd C.left C.right C.closed_l C.closed_r C.normal_l C.normal_r C.compatible_l C.compatible_r x y
      (start _ _ _ C.entered_l) (start _ _ _ C.entered_r) _ _ b a ⟨hb,kb⟩ ⟨ha,ka⟩ C.order _ inj mb ma
    exact eq ▸ yes

/-- A fixed value in the name cube for use outside a realized chart. -/
def zeroNames (n : ℕ) : Fin n → Name := fun _ ↦ ⟨0,by norm_num⟩

end BRW.Simplified.Dimer
