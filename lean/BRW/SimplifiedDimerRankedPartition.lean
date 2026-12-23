module

public import BRW.SimplifiedDimerRankedEndpoint
public import BRW.SimplifiedDimerShapeRecovery

@[expose] public section

/-! The name-ranked, marked finite endpoint determines one complete
colony shape. Its unique vacant child and its actual incidence labellings
are part of the identification. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A complete marked shape representing an original endpoint with its two formal labels and neighbour-name incidence keys. -/
def RepresentsEndpoint (hd : 2≤d) (c : EndpointCode d) (δ : Dir d) (f : List ℕ → Name)
    (hf : Function.Injective f) (U : (List ℕ × Table d) → Finset ℕ) (S : BranchShape d) : Prop :=
  let K := c.realOwners δ
  let rank := rankLabel K (nameOrder K f hf) c.1.exitWord
  ∃ (a : S.Assignment hd) (v : S.Gaps), S.enteredAt hd 0 (formalRootPort hd).outside ∧ S.normalized ∧ S.compatible hd ∧
    c.sample δ∈S.realEvent hd a ∧ (∀ i, i=v) ∧ S.gapKey hd a v=c.1.exitWord ∧ S.labelled hd a rank K.card ∧ U∈S.seedEvent hd a

/-- In a single-vacancy endpoint the range of all addressed gaps is the singleton of the original empty slot. -/
theorem BranchShape.single_gap_keys (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (v : S.Gaps)
    (hu : ∀ i, i=v) : Set.range (S.gapKey hd a)={S.gapKey hd a v} := by
  ext w; exact ⟨fun ⟨i,h⟩ ↦ h.symm.trans (congrArg (S.gapKey hd a) (hu i)),fun h ↦ ⟨v,(Set.mem_singleton_iff.mp h).symm⟩⟩

/-- For each actual finite endpoint whose formal slot points across dimers, the sorted names and one common draw of the marks pick precisely one complete rank-labelled shape. -/
theorem ranked_endpoint_unique (hd : 2≤d) (c : EndpointCode d) (δ : Dir d)
    (cross : base (position 0 (c.steps δ) c.1.exitWord.dropLast)≠base (position 0 (c.steps δ) c.1.exitWord))
    (f : List ℕ → Name) (hf : Function.Injective f) (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) :
    ∃! S, RepresentsEndpoint hd c δ f hf U S := by
  obtain ⟨S,a,v,order,he,hn,hc,⟨q,hq,hv,hX⟩,hu,hl,_,_,hm⟩ := ranked_endpoint_shape hd c δ cross f hf U valid
  have eq : q=c := (endpointCode_record_injective δ hq).symm
  subst q
  refine ⟨S,⟨a,v,he,hn,hc,hX,hu,hv,hl,hm⟩,?_⟩
  rintro V ⟨b,k,he',hn',hc',hY,hu',hk,hl',hm'⟩
  let K := c.realOwners δ
  have key := rankLabel_keys K (nameOrder K f hf) c.1.exitWord (c.vacancy_not_owner δ)
  have incoming {W : BranchShape d} (h : W.enteredAt hd 0 (formalRootPort hd).outside) : W.allowsEntrance hd 0 (formalRootPort hd).outside := by
    cases W with
    | vacant => trivial
    | colony _ _ _ _ => exact h
  apply labelled_shape_unique hd V S b a (c.sample δ) 0 (formalRootPort hd).outside _ key.1 K.card (fun w T ↦ U (w,T))
    (incoming he') (incoming he) hn' hn hc' hc hY hX hl' hl (fun i ↦ (hm' i).symm) (fun i ↦ (hm i).symm)
  rw [V.single_gap_keys hd b k hu',S.single_gap_keys hd a v hu,hk,hv]

/-- Simultaneous almost-sure reconstruction for all original finite endpoint codes and external formal slots under one draw of names and marks. -/
theorem ranked_endpoint_unique_ae (p : CriticalOffspring) (hd : 2≤d) :
    ∀ᵐ Y ∂(nameLaw (List ℕ)).prod (seedLaw p hd), ∃ hf : Function.Injective Y.1, ∀ (c : EndpointCode d) (δ : Dir d),
      base (position 0 (c.steps δ) c.1.exitWord.dropLast)≠base (position 0 (c.steps δ) c.1.exitWord) →
      ∃! S, RepresentsEndpoint hd c δ Y.1 hf Y.2 S := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hname := (Measure.quasiMeasurePreserving_fst (μ := nameLaw (List ℕ)) (ν := seedLaw p hd)).ae (names_injective_ae (List ℕ))
  have hmark := (Measure.quasiMeasurePreserving_snd (μ := nameLaw (List ℕ)) (ν := seedLaw p hd)).ae (seed_valid_ae p hd)
  filter_upwards [hname,hmark] with Y hf hU
  exact ⟨hf,fun c δ cross ↦ ranked_endpoint_unique hd c δ cross Y.1 hf Y.2 hU⟩

end BRW.Simplified.Dimer
