module

public import BRW.SimplifiedDimerEndpointMarks

@[expose] public section

/-! Probability of a prescribed full named and marked shape under the
original endpoint law, with all internal particle configurations summed
once. The events here are tested before taking any mark probabilities. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Independent variable types in the named marked endpoint experiment. -/
abbrev EndpointDraw (d : ℕ) [NeZero d] := SpineRecord d × (List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)

/-- Event that the entire endpoint has the specified named, marked shape, in the prescribed increasing name order. -/
def BranchShape.namedShapeEvent (hd : 2≤d) (S : BranchShape d) (v : S.Gaps) (δ : Dir d)
    {n : ℕ} (order : Fin n ≃ S.Nodes) (B : Set (Fin n → Name)) : Set (EndpointDraw d) :=
  {Y | ∃ a : S.Assignment hd, S.fitsEndpoint hd a v δ Y.1 ∧
    (fun i ↦ Y.2.1 (S.nodeKey hd a (order i)))∈B ∧ StrictMono (fun i ↦ Y.2.1 (S.nodeKey hd a (order i))) ∧ Y.2.2∈S.seedEvent hd a}

/-- The full shape event is measurable jointly in the original record, its names and its mark field. -/
theorem BranchShape.measurable_namedShapeEvent (hd : 2≤d) (S : BranchShape d) (v : S.Gaps) (δ : Dir d)
    {n : ℕ} (order : Fin n ≃ S.Nodes) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    MeasurableSet (S.namedShapeEvent hd v δ order B) := by
  unfold namedShapeEvent; simp only [Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion; intro a
  let f (Y : EndpointDraw d) (i : Fin n) := Y.2.1 (S.nodeKey hd a (order i))
  have hm : Measurable f := Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  have hmono : MeasurableSet {Y | StrictMono (f Y)} := by
    change MeasurableSet {Y | ∀ i j : Fin n, i<j → f Y i<f Y j}
    simp only [Set.ofPred_forall]; exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt ((measurable_pi_apply i).comp hm) ((measurable_pi_apply j).comp hm)
  have hfit : MeasurableSet {R | S.fitsEndpoint hd a v δ R} := by
    unfold fitsEndpoint; simp only [Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun c ↦ (measurableSet_spineRecord_singleton (c.record δ)).inter ((MeasurableSet.const _).inter (.const _))
  exact (measurable_fst hfit).inter ((hm hB).inter (hmono.inter ((measurable_snd.comp measurable_snd) (S.measurable_seedEvent hd a))))

/-- Original endpoint probability of a whole named marked genealogy, with its hidden exit in the opposite piece from the formal root. All prescribed repeated bonds are labelled by their own slots. -/
theorem marked_endpoint_probability (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (hn : S.normalized)
    (hc : S.compatible hd) (v : S.Gaps) (hu : ∀ i, i=v) (hv : 2≤S.gapDepth v)
    (δ : Dir d) (z r : Site d) (ht : S.startsAt hd 0) (hb : S.gapBond hd (r,0) v=(z,z+dirVec δ))
    {n : ℕ} (order : Fin n ≃ S.Nodes) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (S.namedShapeEvent hd v δ order B) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {names | StrictMono names}) * (2*(d:ℝ≥0∞)*S.mass p hd) := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hE := S.measurable_namedShapeEvent hd v δ order hB
  rw [← named_endpoint_density p hd S hc v hu hv δ z r ht hb order hB,Measure.prod_apply hE]
  apply lintegral_congr; intro R
  rw [Measure.prod_apply (measurable_prodMk_left hE)]
  apply lintegral_congr_ae
  filter_upwards [names_injective_ae (List ℕ)] with f hf
  let A (a : S.Assignment hd) := S.fitsEndpoint hd a v δ R ∧
    (fun i ↦ f (S.nodeKey hd a (order i)))∈B ∧ StrictMono (fun i ↦ f (S.nodeKey hd a (order i)))
  have unique {a b} (ha : A a) (ha' : A b) : a=b := by
    obtain ⟨c,hR,hg,he⟩ := ha.1
    obtain ⟨e,hR',hg',he'⟩ := ha'.1
    obtain rfl := endpointCode_record_injective δ (hR'.symm.trans hR)
    exact S.ordered_assignment_unique hd hn hc v hu 0 ht _ a b he he' (hg.trans hg'.symm) order f hf ha.2.2 ha'.2.2
  have value (a) : S.namedEndpoint p hd v δ order B a R f=if A a then S.markProb p hd else 0 := by
    unfold BranchShape.namedEndpoint
    rw [S.endpointOccurrence_fits]
    by_cases h : S.fitsEndpoint hd a v δ R <;> by_cases m : (fun i ↦ f (S.nodeKey hd a (order i)))∈B ∧ StrictMono (fun i ↦ f (S.nodeKey hd a (order i))) <;> simp [A,h,m]
  have test (U) : (R,f,U)∈S.namedShapeEvent hd v δ order B ↔ ∃ a, A a ∧ U∈S.seedEvent hd a := by
    constructor
    · rintro ⟨a,h,m,f,u⟩; exact ⟨a,⟨h,m,f⟩,u⟩
    · rintro ⟨a,⟨h,m,f⟩,u⟩; exact ⟨a,h,m,f,u⟩
  change seedLaw p hd {U | (R,f,U)∈S.namedShapeEvent hd v δ order B} = _
  simp_rw [value]
  by_cases existsA : ∃ a, A a
  · obtain ⟨a,ha⟩ := existsA
    rw [tsum_eq_single a (fun b h ↦ ite_eq_right (fun h' ↦ h (unique h' ha))),ite_eq_left ha]
    have eq : {U | (R,f,U)∈S.namedShapeEvent hd v δ order B}=S.seedEvent hd a := by
      ext U; exact (test U).trans ⟨fun ⟨b,hb,hh⟩ ↦ unique hb ha ▸ hh,fun h ↦ ⟨a,ha,h⟩⟩
    rw [eq,S.seedEvent_mass]
  · have eq : {U | (R,f,U)∈S.namedShapeEvent hd v δ order B}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U h; obtain ⟨a,ha,_⟩ := (test U).mp h; exact existsA ⟨a,ha⟩
    rw [eq,measure_empty,eq_comm,ENNReal.tsum_eq_zero]; exact fun a ↦ ite_eq_right (fun ha ↦ existsA ⟨a,ha⟩)

end BRW.Simplified.Dimer
