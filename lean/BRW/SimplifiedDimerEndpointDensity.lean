module

public import BRW.SimplifiedDimerEndpointShape
public import BRW.SimplifiedDimerGapSites
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! The endpoint configuration product for an addressed marked shape at
the formal exit. Its simplex density counts the original names of the
actual particle representatives and includes the single missing-step factor. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open private directionVector_injective from BRW.ProofGluingReconstruction
variable {d : ℕ} [NeZero d]

/-- On a realised endpoint shape with separated formal incidences the hidden slot is a legal ordinary child at the prescribed parent site with the prescribed step. -/
theorem BranchShape.gap_eligible (hd : 2≤d) (S : BranchShape d) (hc : S.compatible hd) (a : S.Assignment hd)
    (v : S.Gaps) (hv : 2≤S.gapDepth v) (δ : Dir d) (z r : Site d) (ht : S.startsAt hd 0)
    (hb : S.gapBond hd (r,0) v=(z,z+dirVec δ)) (X : Ord.Sample d) (h : X∈S.realEvent hd a) :
    let w := S.gapKey hd a v
    2≤w.length ∧ w∈ordinaryTree X.1 ∧ X.2 w=δ ∧ position 0 X.2 w.dropLast=z := by
  let w := S.gapKey hd a v
  have hl : 2≤w.length := le_trans hv (S.gapDepth_le hd a v)
  have hn : w≠[] := by rintro he; simp [he] at hl
  have he := S.read_gapBond hd hc a v (r,0) ht X h
  change S.gapBond hd (r,0) v=if w=[] then _ else _ at he
  rw [hb,ite_eq_right hn] at he
  obtain ⟨hp,hq⟩ := Prod.mk.inj he
  have endpos : position 0 X.2 w=z+dirVec (X.2 w) := by
    have hw := List.dropLast_append_getLast hn
    calc position 0 X.2 w = position 0 X.2 (w.dropLast++[w.getLast hn]) := congrArg _ hw.symm
         _ = _ := by rw [position_child,hw,hp.symm]
  exact ⟨hl,(S.domain hd a X h).2.1 v,directionVector_injective (add_left_cancel (hq.trans endpos)).symm,hp.symm⟩

/-- On the genuine endpoint law each complete one-gap assignment has exactly 2d times its marked ordinary mass when the distinguished path crosses a colony edge. -/
theorem BranchShape.endpoint_assignment_density (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d)
    (hc : S.compatible hd) (v : S.Gaps) (hu : ∀ i, i=v) (hv : 2≤S.gapDepth v)
    (δ : Dir d) (z r : Site d) (ht : S.startsAt hd 0) (hb : S.gapBond hd (r,0) v=(z,z+dirVec δ))
    (a : S.Assignment hd) :
    (∫⁻ R, S.endpointOccurrence p hd a v δ R ∂endpointMeasure p z) = 2*(d:ℝ≥0∞) * ∫⁻ X, S.occurrence p hd a X ∂Ord.law p d := by
  rw [S.endpointOccurrence_integral p hd a v hu δ z]
  apply congrArg (2*(d:ℝ≥0∞)*·); apply lintegral_congr; intro X
  by_cases h : X∈S.realEvent hd a
  · exact ite_eq_left (S.gap_eligible hd hc a v hv δ z r ht hb X h)
  · rw [S.occurrence_eq_indicator,Set.indicator_of_notMem h]; simp

/-- Original endpoint with independent names read at the addressed representative of every colony in the prescribed order. -/
def BranchShape.namedEndpoint (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (v : S.Gaps)
    (δ : Dir d) {n : ℕ} (order : Fin n ≃ S.Nodes) (B : Set (Fin n → Name)) (a : S.Assignment hd)
    (R : SpineRecord d) (f : List ℕ → Name) : ℝ≥0∞ :=
  let names := fun i ↦ f (S.nodeKey hd a (order i))
  if names∈B ∧ StrictMono names then S.endpointOccurrence p hd a v δ R else 0

/-- Density of a prescribed entire marked colony genealogy on the named simplex under the original endpoint law. The two formal incidences are separated by at least one intercolony edge. -/
theorem named_endpoint_density (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (hc : S.compatible hd)
    (v : S.Gaps) (hu : ∀ i, i=v) (hv : 2≤S.gapDepth v) (δ : Dir d) (z r : Site d) (ht : S.startsAt hd 0)
    (hb : S.gapBond hd (r,0) v=(z,z+dirVec δ)) {n : ℕ} (order : Fin n ≃ S.Nodes) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    (∫⁻ R, ∫⁻ f, ∑' a, S.namedEndpoint p hd v δ order B a R f ∂nameLaw (List ℕ) ∂endpointMeasure p z) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {names | StrictMono names}) * (2*(d:ℝ≥0∞)*S.mass p hd) := by
  let C := Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {names | StrictMono names})
  let E (a : S.Assignment hd) := {f : List ℕ → Name | (fun i ↦ f (S.nodeKey hd a (order i)))∈B ∧ StrictMono (fun i ↦ f (S.nodeKey hd a (order i)))}
  have hE (a) : MeasurableSet (E a) := by
    have hm : Measurable (fun (f : List ℕ → Name) (i : Fin n) ↦ f (S.nodeKey hd a (order i))) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    refine (hm hB).inter ?_
    change MeasurableSet {f : List ℕ → Name | ∀ i j : Fin n, i<j → f (S.nodeKey hd a (order i))<f (S.nodeKey hd a (order j))}
    simp only [Set.ofPred_forall]; exact .iInter fun _ ↦ .iInter fun _ ↦ .iInter fun _ ↦ measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have eq (a R f) : S.namedEndpoint p hd v δ order B a R f=(E a).indicator (fun _ ↦ S.endpointOccurrence p hd a v δ R) f := by
    by_cases hf : f∈E a
    · rw [Set.indicator_of_mem hf]; exact ite_eq_left hf
    · rw [Set.indicator_of_notMem hf]; exact ite_eq_right hf
  have hrow (R) : (∫⁻ f, ∑' a, S.namedEndpoint p hd v δ order B a R f ∂nameLaw (List ℕ)) = C * ∑' a, S.endpointOccurrence p hd a v δ R := by
    simp_rw [eq]; rw [lintegral_tsum (fun a ↦ (measurable_const.indicator (hE a)).aemeasurable),← ENNReal.tsum_mul_left]
    apply tsum_congr; intro a
    rw [lintegral_indicator (hE a),lintegral_const,Measure.restrict_apply_univ,mul_comm]
    exact congrArg (· * _) (named_simplex_mass _ ((S.nodeKey_injective hd a).comp order.injective) hB)
  simp_rw [hrow]
  rw [lintegral_const_mul C (Measurable.tsum fun a ↦ S.measurable_endpointOccurrence p hd a v δ),
    lintegral_tsum (fun a ↦ (S.measurable_endpointOccurrence p hd a v δ).aemeasurable)]
  simp_rw [S.endpoint_assignment_density p hd hc v hu hv δ z r ht hb]
  rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun a ↦ (S.measurable_occurrence p hd a).aemeasurable)]
  simp_rw [S.sum_occurrence,S.score_integral]; rfl

end BRW.Simplified.Dimer
