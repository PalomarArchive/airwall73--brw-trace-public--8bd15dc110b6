module

public import BRW.RecurrenceHiddenNetwork
public import BRW.RecurrencePublicViability
public import BRW.RecurrencePhysicalFreeLabels
public import BRW.RecurrenceFromRealization

@[expose] public section

/-! The actual named and marked network in Proposition 5.6. A public
completion on null records permits total coordinates on the original
product space. Distinct labels for parallel candidates are retained. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

omit [NeZero d] in
theorem completed_incident (q : PublicData d) (v : ℕ) :
    {e | ((PublicData.completedEndpoints q e).1 = v ∨ (PublicData.completedEndpoints q e).2 = v) ∧
      (PublicData.completedEndpoints q e).1 ≠ (PublicData.completedEndpoints q e).2}.Finite := by
  by_cases h : PublicData.viable q
  · obtain ⟨N,hN⟩ := h.2 v
    apply (Finset.range N).finite_toSet.subset
    intro e he
    exact Finset.mem_range.mpr (lt_of_not_ge fun hn => hN e hn (by
      simpa only [Set.mem_ofPred_eq,PublicData.completedEndpoints,ite_eq_left h,PublicData.atVertex] using he))
  · apply (Finset.range (v+1)).finite_toSet.subset
    rintro e he
    simp only [PublicData.completedEndpoints, ite_eq_right h, Set.mem_ofPred_eq] at he
    rw [Finset.mem_coe,Finset.mem_range]
    omega

omit [NeZero d] in
theorem completed_long (q : PublicData d) :
    LongPaths (PublicData.completedRoot q) (LabelStep (PublicData.completedEndpoints q) (fun _ => True)) := by
  by_cases h : PublicData.viable q
  · intro n
    obtain ⟨l,hl,hn⟩ := h.1 n
    simp only [PublicData.completedRoot,ite_eq_left h]
    refine ⟨l,⟨hl.1,hl.2.1,hl.2.2.imp ?_⟩,hn⟩
    exact fun _ _ ⟨e,he⟩ => ⟨e,trivial,by simpa only [PublicData.completedEndpoints,ite_eq_left h,Joins] using he⟩
  · intro n
    let l := List.ofFn fun i : Fin (n+1) => i.val
    simp only [PublicData.completedRoot,ite_eq_right h]
    refine ⟨l,⟨?_,List.nodup_ofFn_ofInjective Fin.val_injective,?_⟩,by simp [l]⟩
    · simp [l,List.ofFn_succ]
    · apply List.isChain_ofFn.mpr
      intro i hi
      exact ⟨i,trivial,Or.inl (ite_eq_right h)⟩

def markedGraph : SampledGraph (MarkedSample d) where
  root z := PublicData.completedRoot (observe z W)
  ends z := PublicData.completedEndpoints (observe z W)
  keep := physicalFree W
  root_m := PublicData.measurable_completedRoot.comp (measurable_observe W)
  ends_m e := (PublicData.measurable_completedEndpoints e).comp (measurable_observe W)
  keep_m := measurableSet_physicalFree W (measurable_observe W)
  incident_finite z := completed_incident (observe z W)
  candidate_long z := completed_long (observe z W)

/-- The unit candidate multigraph with its hidden free ray and finite root
sides. On the full-measure physical event these are the root components
after deleting their respective free edges. -/
def gamma := (markedGraph W).rayData

theorem gamma_observable : (gamma W).Observable (markedSpace d) (observedSpace W) := by
  have hq : Measurable[observedSpace W] (fun z => observe z W) := comap_measurable _
  exact SampledGraph.observable _ _ (markedGraph W) (PublicData.measurable_completedRoot.comp hq)
    (fun e => (PublicData.measurable_completedEndpoints e).comp hq)

private def completedCoding {z : MarkedSample d} (H : SampleNames p z)
    (hf : ∀ C : MarkedColony p z, {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite)
    (hv : PublicData.viable (observe z W)) :
    SampleForestCoding z.1 (marking p z) (fun e => ((markedGraph W).ends z e).1)
      (fun e => ((markedGraph W).ends z e).2) ((markedGraph W).root z) := by
  let R := H.forestCoding W hf
  have he (e : ℕ) : (markedGraph W).ends z e = SampleNames.rawEnds (z := z) W e := ite_eq_left hv
  have ho : (markedGraph W).root z = PublicData.rootCode (observe z W) := ite_eq_left hv
  exact {
    component := R.component
    root_component := R.root_component.trans ho.symm
    finite_components := R.finite_components
    originalPair := R.originalPair
    candidate := fun C D ha hn => by
      obtain ⟨e,hi,hend⟩ := R.candidate C D ha hn
      exact ⟨e,hi,by rw [he]; exact hend⟩
    fixed := fixedAt W z
    components_iff := R.components_iff
    decode := fun e hne => by
      rw [he] at hne ⊢
      exact R.decode e hne
    unused := fun e heq => R.unused e (by rwa [he] at heq)
    duplicate_free := fun e he₁ f he₂ h => R.duplicate_free (by simpa only [Set.mem_ofPred_eq,he] using he₁)
      (by simpa only [Set.mem_ofPred_eq,he] using he₂) h
  }

theorem markedGraph_coding_ae (hd : 6 ≤ d) :
    ∀ᵐ z ∂markedLaw p d, ∃ R : SampleForestCoding z.1 (marking p z)
      (fun e => ((markedGraph W).ends z e).1) (fun e => ((markedGraph W).ends z e).2) ((markedGraph W).root z),
      R.fixed = fixedAt W z ∧ ∀ e, (markedGraph W).keep z e ↔ IsFreeLabel R.toCandidateRealization R.fixed e := by
  filter_upwards [sampleNames_ae p (show 4 < d by omega), finite_frozen_components_ae p d hd W, viable_ae p d hd W]
    with z H hf hv
  exact ⟨completedCoding W H hf hv,rfl,H.physicalFree_iff W hf⟩

end BRW.Recurrence
