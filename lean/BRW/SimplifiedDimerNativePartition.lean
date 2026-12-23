module

public import BRW.SimplifiedDimerEndpointLayout

@[expose] public section

/-! Disintegration of the actual marked endpoint integral over a
countable, exhaustive and almost surely disjoint family of complete
rank-labelled shapes, retaining both formal incidences. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The entire endpoint charts form a countable family, as their rank-labelled shapes already determine their orders and formal gaps. -/
instance countableRankedChart (hd : 2≤d) : Countable (RankedChart hd) := (RankedChart.shape_injective hd).countable

/-- The actual uniquely ranked endpoint has a chart whose intrinsic label convention can be read directly on its finite tables. -/
theorem original_chart_exists (hd : 2≤d) (c : EndpointCode d) (f : List ℕ → Name) (hf : Function.Injective f)
    (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) :
    ∃ C : RankedChart hd, (c.record (formalExitDir hd),f,U)∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ := by
  let δ := formalExitDir hd
  let K := c.realOwners δ
  let o := nameOrder K f hf
  let rank := rankLabel K o c.1.exitWord
  obtain ⟨S,a,v,ord,ent,hn,hc,fit,hu,lab,keys,mono,mark⟩ := ranked_endpoint_shape hd c δ (c.formal_cross hd) f hf U valid
  have ⟨e,hr,ev,_⟩ := fit
  have same : e=c := (endpointCode_record_injective δ hr).symm
  have gap : S.gapKey hd a v=c.1.exitWord := same ▸ ev
  have key := rankLabel_keys K o c.1.exitWord (c.vacancy_not_owner δ)
  have vacuum (u) : rank (S.gapKey hd a u)=K.card+1 := by rw [hu u,gap]; exact key.2.2.1
  have ranks (u : S.Nodes) : rank (S.nodeKey hd a u)=(ord.symm u).val := by
    obtain ⟨i,rfl⟩ := ord.surjective u
    rw [keys,ord.symm_apply_apply]; exact key.2.2.2 i
  have layout := (S.rankLayout_iff hd a rank K.card (K.card+1) vacuum).mpr lab
  rw [funext ranks] at layout
  let C : RankedChart hd := ⟨S,K.card,ord,v,hu,ent,hn,hc,layout⟩
  exact ⟨C,a,fit,Set.mem_univ _,mono,mark⟩

/-- The event of a whole specified intrinsic shape under the actual named and marked endpoint measure. It includes every possible increasing ordering of its finite node set. -/
def intrinsicShapeEvent (hd : 2≤d) (S : BranchShape d) : Set (EndpointDraw d) :=
  {Y | ∃ C : RankedChart hd, C.shape=S ∧ Y∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ}

/-- Measurability of the intrinsic shape event on the original endpoint sample. -/
theorem measurable_intrinsicShapeEvent (hd : 2≤d) (S : BranchShape d) : MeasurableSet (intrinsicShapeEvent hd S) := by
  unfold intrinsicShapeEvent; simp only [Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun C ↦ (MeasurableSet.const _).inter (C.shape.measurable_namedShapeEvent hd C.gap _ C.order .univ)

/-- Exactly one of the countably many intrinsic shape events occurs in the original marked endpoint experiment, including where both formal incidences have the same colony. -/
theorem native_shape_partition (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃! S, Y∈intrinsicShapeEvent hd S := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hfields := (Measure.quasiMeasurePreserving_snd (μ := nameLaw (List ℕ)) (ν := seedLaw p hd)).ae (seed_valid_ae p hd)
  filter_upwards [native_ranked_endpoint_ae p hd z,Measure.quasiMeasurePreserving_snd.ae hfields] with Y h valid
  rcases Y with ⟨R,f,U⟩
  obtain ⟨c,hf,hr,_,_⟩ := h
  change R=c.record (formalExitDir hd) at hr
  subst R
  obtain ⟨C,hC⟩ := original_chart_exists hd c f hf U valid
  refine ⟨C.shape,⟨C,rfl,hC⟩,?_⟩
  rintro S ⟨D,rfl,hD⟩
  exact ranked_charts_separate hd c f hf U valid D C hD hC

/-- Sum the original μ_z integral over its genuine whole-shape partition for every nonnegative measurable test of the native tree, names and marks. -/
theorem endpoint_shape_disintegration (p : CriticalOffspring) (hd : 2≤d) (z : Site d) (f : EndpointDraw d → ℝ≥0∞) (hf : Measurable f) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, f Y ∂μ)=∑' S : BranchShape d, ∫⁻ Y in intrinsicShapeEvent hd S, f Y ∂μ := by
  dsimp only
  simp_rw [← lintegral_indicator (measurable_intrinsicShapeEvent hd _)]
  rw [← lintegral_tsum (fun S ↦ (hf.indicator (measurable_intrinsicShapeEvent hd S)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [native_shape_partition p hd z] with Y part
  obtain ⟨S,hS,hu⟩ := part
  rw [tsum_eq_single S (fun T ne ↦ Set.indicator_of_notMem (fun h ↦ ne (hu T h)) _),Set.indicator_of_mem hS]

/-- The partition on the original endpoint includes the entire chart order; hence even a permutation of identical physical bonds cannot duplicate a name event. -/
theorem native_chart_partition (p : CriticalOffspring) (hd : 2≤d) (z : Site d) :
    ∀ᵐ Y ∂(endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)),
      ∃! C : RankedChart hd, Y∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ := by
  filter_upwards [native_shape_partition p hd z] with Y part
  obtain ⟨S,⟨C,rfl,hC⟩,hu⟩ := part
  exact ⟨C,hC,fun D hD ↦ RankedChart.shape_injective hd (hu D.shape ⟨D,rfl,hD⟩)⟩

/-- Disintegrate every nonnegative measurable endpoint test directly over the countable complete ordered diagrams whose individual native probabilities have the product formula. -/
theorem endpoint_chart_disintegration (p : CriticalOffspring) (hd : 2≤d) (z : Site d) (f : EndpointDraw d → ℝ≥0∞) (hf : Measurable f) :
    let μ := (endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))
    (∫⁻ Y, f Y ∂μ)=∑' C : RankedChart hd, ∫⁻ Y in C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ, f Y ∂μ := by
  let E (C : RankedChart hd) := C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order Set.univ
  have hm (C : RankedChart hd) : MeasurableSet (E C) := C.shape.measurable_namedShapeEvent hd C.gap _ C.order .univ
  dsimp only
  change _=∑' C : RankedChart hd, ∫⁻ Y in E C, f Y ∂_
  simp_rw [← lintegral_indicator (hm _)]
  rw [← lintegral_tsum (fun C ↦ (hf.indicator (hm C)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [native_chart_partition p hd z] with Y part
  obtain ⟨C,hC,hu⟩ := part
  rw [tsum_eq_single C (fun D ne ↦ Set.indicator_of_notMem (fun h ↦ ne (hu D h)) _),Set.indicator_of_mem hC]

end BRW.Simplified.Dimer
