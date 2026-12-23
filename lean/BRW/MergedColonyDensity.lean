module

public import BRW.MergedNonzeroGap

@[expose] public section

/-! On an injective name draw the whole named tree singles out an
assignment. Sum its joint event on names and seeds before integrating
the endpoint, also when the two formal labels use the same colony. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Merged.Ports
open Simplified Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2 ≤ d}

theorem colony_fibre (p : CriticalOffspring) (S : BranchShape d) (hn : S.normalized)
    (hc : S.compatible hd) (v : S.Gaps) (hu : ∀ i, i = v) (δ : Dir d)
    (ht : S.startsAt hd 0) {n : ℕ} (order : Fin n ≃ S.Nodes)
    {B : Set (Fin n → Name)} (hB : MeasurableSet B) (R : SpineRecord d) :
    ((nameLaw (List ℕ)).prod (seedLaw p hd))
        {U | (R,U) ∈ S.namedShapeEvent hd v δ order B} =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {a | StrictMono a}) *
        ∑' a, S.endpointOccurrence p hd a v δ R := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  let ν := (nameLaw (List ℕ)).prod (seedLaw p hd)
  let key (a : S.Assignment hd) (i : Fin n) := S.nodeKey hd a (order i)
  let N (a : S.Assignment hd) := {f : List ℕ → Name |
    (fun i ↦ f (key a i)) ∈ B ∧ StrictMono (fun i ↦ f (key a i))}
  let F (a : S.Assignment hd) : Set ((List ℕ → Name) × ((List ℕ × Table d) → Finset ℕ)) :=
    {U | S.fitsEndpoint hd a v δ R ∧ U.1 ∈ N a ∧ U.2 ∈ S.seedEvent hd a}
  have prod (a : S.Assignment hd) :
      F a = if S.fitsEndpoint hd a v δ R then N a ×ˢ S.seedEvent hd a else ∅ := by
    ext U
    by_cases hf : S.fitsEndpoint hd a v δ R <;> simp [F,hf]
  have hm (a) : MeasurableSet (N a) := by
    have hme : Measurable (fun (f : List ℕ → Name) i ↦ f (key a i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    refine (hme hB).inter ?_
    change MeasurableSet {f : List ℕ → Name | ∀ i j : Fin n, i < j → f (key a i) < f (key a j)}
    simp only [Set.ofPred_forall]
    exact .iInter fun _ ↦ .iInter fun _ ↦ .iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have hF (a) : MeasurableSet (F a) := by
    rw [prod]
    split
    · exact (hm a).prod (S.measurable_seedEvent hd a)
    · exact .empty
  have disj : Pairwise (fun a b ↦ AEDisjoint ν (F a) (F b)) := by
    intro a b hab
    suffices ∀ᵐ U ∂ν, U ∉ F a ∩ F b from by
      simpa [AEDisjoint] using ae_iff.mp this
    have hnames : ∀ᵐ U ∂ν, Function.Injective U.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae (names_injective_ae (List ℕ))
    filter_upwards [hnames] with U hU h
    obtain ⟨⟨⟨c,hc',ha,he⟩,⟨_,hmono⟩,_⟩,⟨⟨c',hc'',hb,he'⟩,⟨_,hmono'⟩,_⟩⟩ := h
    obtain rfl := endpointCode_record_injective δ (hc''.symm.trans hc')
    exact hab (S.ordered_assignment_unique hd hn hc v hu 0 ht _ a b he he'
      (ha.trans hb.symm) order U.1 hU hmono hmono')
  have hu' : {U | (R,U) ∈ S.namedShapeEvent hd v δ order B} = ⋃ a, F a := by
    ext U
    simp [F,N,key,BranchShape.namedShapeEvent,and_assoc]
  rw [hu',measure_iUnion₀ disj (fun a ↦ (hF a).nullMeasurableSet),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [prod,S.endpointOccurrence_fits]
  split
  · have hk : Function.Injective (key a) := (S.nodeKey_injective hd a).comp order.injective
    rw [Measure.prod_prod,S.seedEvent_mass,← named_simplex_mass _ hk hB]
  · rw [measure_empty,mul_zero]

theorem marked_shape (p : CriticalOffspring) (S : BranchShape d) (hn : S.normalized)
    (hc : S.compatible hd) (v : S.Gaps) (hu : ∀ i, i = v) (δ : Dir d)
    {z : Site d} (hz : z ≠ 0) (ht : S.startsAt hd 0)
    (hb : S.gapBond hd (0,0) v = (z,z+dirVec δ))
    {n : ℕ} (order : Fin n ≃ S.Nodes) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))
        (S.namedShapeEvent hd v δ order B) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {a | StrictMono a}) *
        (2*(d:ℝ≥0∞)*S.mass p hd) := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  rw [Measure.prod_apply (S.measurable_namedShapeEvent hd v δ order hB)]
  simp_rw [show ∀ R, Prod.mk R ⁻¹' S.namedShapeEvent hd v δ order B =
    {U | (R,U) ∈ S.namedShapeEvent hd v δ order B} from fun _ ↦ rfl,
    colony_fibre p S hn hc v hu δ ht order hB]
  rw [lintegral_const_mul _ (Measurable.tsum fun a ↦ S.measurable_endpointOccurrence p hd a v δ),
    lintegral_tsum (fun a ↦ (S.measurable_endpointOccurrence p hd a v δ).aemeasurable)]
  simp_rw [assigned p S hc v hu δ hz ht hb]
  rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun a ↦ (S.measurable_occurrence p hd a).aemeasurable)]
  simp_rw [S.sum_occurrence,S.score_integral]

end BRW.Merged.Ports
