module

public import BRW.SimplifiedDimerAddressMarks
public import BRW.SimplifiedDimerNativeExchange

@[expose] public section

/-! The original finite marked pairing in addressed incidence coordinates.
One realized interior assignment, selected before sampling marks, fixes
the simultaneous permutation of every local table. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- All marks of a complete shape as subsets of the actual particle-pair
addresses, including the extra unsampled terminal incidence. -/
def BranchShape.addressSeedEvent (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) : Set ((List ℕ × Table d) → Finset ℕ) :=
  {U | ∀ i, let e := S.addressPermutation hd a [] i
            U (S.nodeKey hd a i,renameTable (S.tableAt i) e)=e.finsetCongr (S.marksAt i)}

/-- Testing all addressed marks in the same seed draw is Borel. -/
theorem BranchShape.measurable_addressSeedEvent (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    MeasurableSet (S.addressSeedEvent hd a) := by
  unfold addressSeedEvent; simp only [Set.ofPred_forall]
  exact .iInter fun i ↦ measurable_pi_apply _ (measurableSet_singleton _)

/-- The specified full mark pattern has the same probability in both
incidence coordinates on the actual assigned shape. -/
theorem BranchShape.addressSeedEvent_probability (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    seedLaw p hd (S.addressSeedEvent hd a)=seedLaw p hd (S.seedEvent hd a) := by
  let r := S.nodeKey hd a
  let e := S.addressPermutation hd a []
  let b (i : S.Nodes) := (e i).finsetCongr (S.marksAt i)
  let B := Set.pi (Set.univ : Set S.Nodes) fun i ↦ {b i}
  have ms : MeasurableSet B := .pi (Set.to_countable _) fun i _ ↦ measurableSet_singleton _
  let f (U : (List ℕ × Table d) → Finset ℕ) (i) := (e i).finsetCongr (U (r i,S.tableAt i))
  let g (U : (List ℕ × Table d) → Finset ℕ) (i) := U (r i,renameTable (S.tableAt i) (e i))
  have mf : Measurable f := Measurable.of_eval fun i ↦ (measurable_of_countable (e i).finsetCongr).comp (measurable_pi_apply _)
  have mg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have eq := congrArg (fun μ : Measure (S.Nodes → Finset ℕ) ↦ μ B) (S.addressed_mark_law p hd a)
  change (seedLaw p hd).map f B=(seedLaw p hd).map g B at eq
  rw [Measure.map_apply mf ms,Measure.map_apply mg ms] at eq
  have hf : f ⁻¹' B=S.seedEvent hd a := by
    ext U; change (∀ i∈Set.univ, f U i∈({b i}:Set (Finset ℕ))) ↔ _
    simp only [Set.mem_univ,forall_true_left,Set.mem_singleton_iff]
    exact ⟨fun h i ↦ (e i).finsetCongr.injective (h i),fun h i ↦ congrArg (e i).finsetCongr (h i)⟩
  have hg : g ⁻¹' B=S.addressSeedEvent hd a := by
    ext U; change (∀ i∈Set.univ, g U i∈({b i}:Set (Finset ℕ))) ↔ _
    simp only [Set.mem_univ,forall_true_left,Set.mem_singleton_iff]; rfl
  rwa [hf,hg,eq_comm] at eq

/-- Whole native endpoint chart event read using the true assigned
addresses of all port marks. -/
def RankedChart.addressEvent (C : RankedChart hd) (B : Set (Fin C.count → Name)) : Set (EndpointDraw d) :=
  {Y | ∃ a : C.shape.Assignment hd, C.shape.fitsEndpoint hd a C.gap (formalExitDir hd) Y.1 ∧
    (fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i)))∈B ∧ StrictMono (fun i ↦ Y.2.1 (C.shape.nodeKey hd a (C.order i))) ∧
    Y.2.2∈C.shape.addressSeedEvent hd a}

/-- Joint measurability on the original endpoint of the complete
address-labelled chart with an arbitrary Borel test of all names. -/
theorem RankedChart.measurable_addressEvent (C : RankedChart hd) {B : Set (Fin C.count → Name)} (hB : MeasurableSet B) :
    MeasurableSet (C.addressEvent B) := by
  unfold addressEvent; simp only [Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion; intro a
  let f (Y : EndpointDraw d) (i : Fin C.count) := Y.2.1 (C.shape.nodeKey hd a (C.order i))
  have hm : Measurable f := Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  have mono : MeasurableSet {Y | StrictMono (f Y)} := by
    change MeasurableSet {Y | ∀ i j : Fin C.count, i<j → f Y i<f Y j}
    simp only [Set.ofPred_forall]; exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt ((measurable_pi_apply i).comp hm) ((measurable_pi_apply j).comp hm)
  have fit : MeasurableSet {R | C.shape.fitsEndpoint hd a C.gap (formalExitDir hd) R} := by
    unfold BranchShape.fitsEndpoint; simp only [Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun c ↦ (measurableSet_spineRecord_singleton (c.record _)).inter ((MeasurableSet.const _).inter (.const _))
  exact (measurable_fst fit).inter ((hm hB).inter (mono.inter ((measurable_snd.comp measurable_snd) (C.shape.measurable_addressSeedEvent hd a))))

/-- For each fixed tree record and vector of distinct true names, the
two full marked chart events have identical conditional probabilities.
The proof selects the unique actual assignment before comparing mark laws. -/
theorem RankedChart.address_fibre (C : RankedChart hd) (p : CriticalOffspring) (R : SpineRecord d) (f : List ℕ → Name)
    (inj : Function.Injective f) (B : Set (Fin C.count → Name)) :
    seedLaw p hd {U | (R,f,U)∈C.addressEvent B}=seedLaw p hd {U | (R,f,U)∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order B} := by
  let A (a : C.shape.Assignment hd) := C.shape.fitsEndpoint hd a C.gap (formalExitDir hd) R ∧
    (fun i ↦ f (C.shape.nodeKey hd a (C.order i)))∈B ∧ StrictMono (fun i ↦ f (C.shape.nodeKey hd a (C.order i)))
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize eq : C.shape=S at h ⊢; cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have uniq {a b} (ha : A a) (hb : A b) : a=b := by
    obtain ⟨c,hR,hg,he⟩ := ha.1
    obtain ⟨k,hR',hg',he'⟩ := hb.1
    obtain rfl := endpointCode_record_injective _ (hR'.symm.trans hR)
    exact C.shape.ordered_assignment_unique hd C.normal C.consistent C.gap C.only_gap 0 start _ a b he he' (hg.trans hg'.symm) C.order f inj ha.2.2 hb.2.2
  have events (J : C.shape.Assignment hd → Set ((List ℕ × Table d) → Finset ℕ)) :
      {U | ∃ a, C.shape.fitsEndpoint hd a C.gap (formalExitDir hd) R ∧ (fun i ↦ f (C.shape.nodeKey hd a (C.order i)))∈B ∧
        StrictMono (fun i ↦ f (C.shape.nodeKey hd a (C.order i))) ∧ U∈J a}={U | ∃ a, A a ∧ U∈J a} := by
    ext U; exact ⟨fun ⟨a,h,k,m,b⟩ ↦ ⟨a,⟨h,k,m⟩,b⟩,fun ⟨a,⟨h,k,m⟩,b⟩ ↦ ⟨a,h,k,m,b⟩⟩
  change seedLaw p hd {U | ∃ a, _ ∧ _ ∧ _ ∧ U∈C.shape.addressSeedEvent hd a}=seedLaw p hd {U | ∃ a, _ ∧ _ ∧ _ ∧ U∈C.shape.seedEvent hd a}
  rw [events,events]
  by_cases ex : ∃ a, A a
  · obtain ⟨a,ha⟩ := ex
    have single (J : C.shape.Assignment hd → Set ((List ℕ × Table d) → Finset ℕ)) :
        {U | ∃ b, A b ∧ U∈J b}=J a := by
      ext U; exact ⟨fun ⟨b,hb,h⟩ ↦ uniq hb ha ▸ h,fun h ↦ ⟨a,ha,h⟩⟩
    rw [single,single]; exact C.shape.addressSeedEvent_probability p hd a
  · have empty (J : C.shape.Assignment hd → Set ((List ℕ × Table d) → Finset ℕ)) :
        {U | ∃ b, A b ∧ U∈J b}=∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨b,hb,_⟩ ↦ ex ⟨b,hb⟩
    rw [empty,empty]

/-- For any distribution of the finite endpoint record, the whole
address-marked event has exactly its native ranked probability for every
joint Borel condition on all its names. -/
theorem RankedChart.address_probability (C : RankedChart hd) (p : CriticalOffspring) (μ : Measure (SpineRecord d)) {B : Set (Fin C.count → Name)} (hB : MeasurableSet B) :
    let ν := μ.prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    ν (C.addressEvent B)=ν (C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order B) := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  dsimp only
  rw [Measure.prod_apply (C.measurable_addressEvent hB),Measure.prod_apply (C.shape.measurable_namedShapeEvent hd C.gap _ C.order hB)]
  apply lintegral_congr; intro R
  rw [Measure.prod_apply (measurable_prodMk_left (C.measurable_addressEvent hB)),Measure.prod_apply (measurable_prodMk_left (C.shape.measurable_namedShapeEvent hd C.gap _ C.order hB))]
  apply lintegral_congr_ae; filter_upwards [names_injective_ae (List ℕ)] with f inj
  exact C.address_fibre p R f inj B

end BRW.Simplified.Dimer
