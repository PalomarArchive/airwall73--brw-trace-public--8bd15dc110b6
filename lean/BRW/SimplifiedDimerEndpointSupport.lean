module

public import BRW.SimplifiedDimerShapeCodes
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! Almost-sure support of the original marked endpoint law on complete
named shapes with the prescribed formal exit in the second coordinate. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
variable {d : ℕ} [NeZero d]

/-- The hidden formal exit points along the positive second coordinate at the tip. -/
def formalExitDir (hd : 2≤d) : Dir d := (⟨1,by omega⟩,true)

/-- At every lattice site the prescribed formal exit is external to its dimer. -/
theorem formalExitDir_cross (hd : 2≤d) (x : Site d) : base x≠base (x+dirVec (formalExitDir hd)) := by
  let j : Fin d := ⟨1,by omega⟩
  intro eq
  have hh := congrFun eq j
  simp [base,Pi.add_apply,formalExitDir,dirVec,j] at hh

/-- The address code read at the hidden slot gives precisely this external physical step. -/
theorem EndpointCode.formal_cross (c : EndpointCode d) (hd : 2≤d) :
    base (position 0 (c.steps (formalExitDir hd)) c.1.exitWord.dropLast)≠base (position 0 (c.steps (formalExitDir hd)) c.1.exitWord) := by
  let δ := formalExitDir hd
  let v := c.1.exitWord
  have e := List.dropLast_append_getLast c.1.exit_nonempty
  have pos : position 0 (c.steps δ) v=position 0 (c.steps δ) v.dropLast+dirVec δ := by
    calc
      _ = position 0 (c.steps δ) (v.dropLast++[v.getLast c.1.exit_nonempty]) := congrArg _ e.symm
      _ = _ := by rw [position_child,e,c.exit_step]
  change base (position 0 (c.steps δ) v.dropLast)≠base (position 0 (c.steps δ) v)
  rw [pos]; exact formalExitDir_cross hd _

/-- Under the actual endpoint measure, the whole addressed record has a unique real finite code at the prescribed endpoint site. -/
theorem endpoint_code_ae (p : CriticalOffspring) (z : Site d) (δ : Dir d) :
    ∀ᵐ R ∂endpointMeasure p z, ∃! c : EndpointCode d, R=c.record δ ∧ 2≤c.1.exitWord.length ∧
      position 0 (c.steps δ) c.1.exitWord.dropLast=z := by
  let E (R : SpineRecord d) := ∃ c : EndpointCode d, R=c.record δ ∧ 2≤c.1.exitWord.length ∧ position 0 (c.steps δ) c.1.exitWord.dropLast=z
  have hm : MeasurableSet {R | E R} := by
    simp only [E,Set.ofPred_exists,Set.ofPred_and]
    exact .iUnion fun c ↦ (measurableSet_spineRecord_singleton _).inter ((MeasurableSet.const _).inter (.const _))
  have cover : ∀ᵐ R ∂endpointMeasure p z, E R := by
    unfold endpointMeasure; apply Measure.ae_sum_iff.mpr; intro n
    apply (ae_map_iff (measurable_truncateSpine _).aemeasurable hm).mpr
    apply (ae_restrict_iff' (measurableSet_endpoint _ _)).mpr
    filter_upwards [endpointCode_partition p δ] with ω h hz
    obtain ⟨c,⟨hl,hc⟩,_⟩ := h (n+1)
    have info := c.actual δ _ hl hc
    exact ⟨c,info.1,by omega,info.2.symm.trans hz⟩
  filter_upwards [cover] with R h
  obtain ⟨c,hr,len,site⟩ := h
  exact ⟨c,⟨hr,len,site⟩,fun b hb ↦ endpointCode_record_injective δ (hb.1.symm.trans hr)⟩

/-- On the full native experiment, a single pair of independent fields of names and marks and the prescribed hidden exit select a unique finite ranked marked shape almost surely under μ_z. -/
theorem native_ranked_endpoint_ae (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    let δ := formalExitDir hd
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃ (c : EndpointCode d) (hf : Function.Injective Y.2.1), Y.1=c.record δ ∧
        position 0 (c.steps δ) c.1.exitWord.dropLast=z ∧ ∃! S, RepresentsEndpoint hd c δ Y.2.1 hf Y.2.2 S := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (endpoint_code_ae p z (formalExitDir hd)),
    Measure.quasiMeasurePreserving_snd.ae (ranked_endpoint_unique_ae p hd)] with Y h k
  obtain ⟨c,⟨eq,_,ht⟩,_⟩ := h
  obtain ⟨inj,hu⟩ := k
  exact ⟨c,inj,eq,ht,hu c _ (c.formal_cross hd)⟩

end BRW.Simplified.Dimer
