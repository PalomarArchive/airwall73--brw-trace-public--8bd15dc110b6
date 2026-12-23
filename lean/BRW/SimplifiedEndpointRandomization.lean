module

public import BRW.SimplifiedEndpointRelabel

@[expose] public section

/-! Joint transport of the native i.i.d. names and the complete independent
bond matchings. Both experiments sample every star and terminal at once. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Relabel a single draw of all original particle and terminal names. -/
def endpointNamesMap {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d)
    (x : (vacantNetwork ω (endpointDepth c d)).Names) :
    TreeNames (pooledVertices c (reversePrefix d (facingStep c))) :=
  x ∘ ((toPoolStar h).sumCongr (toPoolPort h)).symm

/-- Reading the relabelled stars and terminals preserves the full product of uniform name laws. -/
theorem endpointNames_preserving {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    MeasurePreserving (endpointNamesMap h) (nameLaw _) (nameLaw _) :=
  ⟨Measurable.of_eval (fun _ ↦ measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj ((toPoolStar h).sumCongr (toPoolPort h)).symm.injective⟩

/-- Relabelling the entire completion array is measurable at every bond. -/
theorem measurable_endpointMatchingMap {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) : Measurable (endpointMatchingMap h hz) := by
  apply Measurable.of_eval; intro b
  exact (measurable_of_countable ((endpointLeft h hz b).prodCongr (endpointRight h hz b)).finsetCongr).comp (measurable_pi_apply b)

/-- The joint pushforward of the uncut tree's independent names and true-matching completions is the reconnected two-ordinary-tree law. -/
theorem endpoint_randomization_preserving {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) :
    MeasurePreserving (Prod.map (endpointNamesMap h) (endpointMatchingMap h hz))
      ((vacantNetwork ω (endpointDepth c d)).law (vacantNetwork_finite h))
      (joinedPairLaw ((reversed_facing_iff z c d).mpr hz)) := by
  let f := reversePrefix d (facingStep c)
  let G := vacantNetwork ω (endpointDepth c d)
  let face := (reversed_facing_iff z c d).mpr hz
  let _ := G.finite_ends (vacantNetwork_finite h)
  let _ (b) : Fintype (G.Left b) := Fintype.ofFinite _
  let _ (b) : Fintype (G.Right b) := Fintype.ofFinite _
  let T : Set (List ℕ) := pooledVertices c f
  let S := pooledSite z c f
  let _ (b) := leftTerminalFintype T S b (pooled_finite z c f b)
  let _ (b) := rightTerminalFintype T S b (pooled_finite z c f b)
  let m := G.required (vacantNetwork_finite h)
  have hm := G.required_matching (vacantNetwork_finite h)
  let _ : IsProbabilityMeasure (Shearer.independentCompletions m) := Shearer.independentCompletions_probability _ hm
  have hh : (Shearer.independentCompletions m).map (endpointMatchingMap h hz) =
      Shearer.independentCompletions (endpointMatchingMap h hz m) :=
    independentCompletions_relabel (endpointLeft h hz) (endpointRight h hz) m hm
  have H : MeasurePreserving (endpointMatchingMap h hz) (Shearer.independentCompletions m)
      (Shearer.independentCompletions (endpointMatchingMap h hz m)) := ⟨measurable_endpointMatchingMap h hz,hh⟩
  let _ : IsProbabilityMeasure (nameLaw (G.Stars ⊕ G.Ends)) := inferInstance
  have sf {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] : SFinite μ := inferInstance
  let nameFin := sf (nameLaw (G.Stars ⊕ G.Ends))
  let matchFin := sf (Shearer.independentCompletions m)
  have ha := @MeasurePreserving.prod _ _ _ _ _ _ _ _ _ _ _ _ nameFin matchFin _ _ (endpointNames_preserving h) H
  rw [show endpointMatchingMap h hz m=_ from endpointMatching_required h hz] at ha
  exact ha

/-- Names of a star and a terminal retain their original coordinates, including the name of a star carrying several terminals on one bond. -/
theorem endpoint_name_read {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d)
    (N : (vacantNetwork ω (endpointDepth c d)).Names) :
    (∀ u, endpointNamesMap h N (.inl (endpointStarEquiv c d u))=N (.inl (nativeStarEquiv h u))) ∧
    (∀ q, endpointNamesMap h N (.inr (endpointPortEquiv c d q))=N (.inr (nativePortEquiv h q))) := by
  constructor <;> intro u <;> simp [endpointNamesMap,toPoolStar,toPoolPort]

/-- Each named terminal has the same name, carrier name, and two physical sites under the joint transport. -/
theorem endpoint_named_record {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (N : (vacantNetwork ω (endpointDepth c d)).Names) (q) :
    namedTerminal (pooledSite z c (reversePrefix d (facingStep c))) (endpointNamesMap h N) (toPoolPort h q)=
      (vacantNetwork ω (endpointDepth c d)).record N q := by
  obtain ⟨a,rfl⟩ := (nativePortEquiv h).surjective q
  have eq : toPoolPort h (nativePortEquiv h a)=endpointPortEquiv c d a := by simp [toPoolPort]
  rw [eq]
  unfold namedTerminal VacantNetwork.record
  simp only [endpointPort_carrier, (endpoint_name_read h N).1, (endpoint_name_read h N).2,
    (endpointPort_sites h hz a).1,(endpointPort_sites h hz a).2]
  congr 2 <;> first
    | exact congrArg Sum.inl (Subtype.ext ((nativeStar_word h _).trans ((original_carrier ..).trans (congrArg Prod.fst (nativePort_words h a)).symm)))
    | rw [nativePort_words]

/-- The near root is read at the original empty word. -/
theorem pooledRoot_eq_endpoint (c d : SpatialCutPrefix) :
    pooledRoot c (reversePrefix d (facingStep c))=endpointStarEquiv c d (.inl (componentRoot c)) := by
  apply Subtype.ext
  change _=(poolStarEquiv _ _ _).val
  rw [poolStar_word]; rfl

/-- Pushing an original sample of names and all completions through the identification preserves every field of the public observation. -/
theorem endpoint_observe {c d : SpatialCutPrefix} {ω : SpatialSample starDim} {z : Site starDim} (h : ω∈jointCut c d)
    (hz : position c.arrivalSite d.directions d.1.exitWord.dropLast=z) (X) :
    pooledObservation (Prod.map (endpointNamesMap h) (endpointMatchingMap h hz) X) =
      (vacantNetwork ω (endpointDepth c d)).observe (nativeStarEquiv h (.inl (componentRoot c))) X := by
  let f := reversePrefix d (facingStep c)
  let S := pooledSite z c f
  let N := endpointNamesMap h X.1
  let M := endpointMatchingMap h hz X.2
  let G := vacantNetwork ω (endpointDepth c d)
  change Observations.mk _ _ _ _ = Observations.mk _ _ _ _
  rw [Observations.mk.injEq]
  refine ⟨Set.ext fun s ↦ ?_,Set.ext fun t ↦ ?_,?_,Set.ext fun e ↦ ?_⟩
  · have star (u) : (N (.inl (endpointStarEquiv c d u)),S (endpointStarEquiv c d u).val)=
        (X.1 (.inl (nativeStarEquiv h u)),G.site (nativeStarEquiv h u).val) := by
      exact Prod.ext ((endpoint_name_read h X.1).1 u) ((endpointStar_site h hz u).trans (congrArg G.site (nativeStar_word h u)).symm)
    constructor
    · rintro ⟨w,rfl⟩; obtain ⟨u,rfl⟩ := (endpointStarEquiv c d).surjective w; exact ⟨_,(star u).symm⟩
    · rintro ⟨w,rfl⟩; obtain ⟨u,rfl⟩ := (nativeStarEquiv h).surjective w; exact ⟨_,star u⟩
  · constructor
    · rintro ⟨w,rfl⟩; obtain ⟨u,rfl⟩ := (toPoolPort h).surjective w; exact ⟨_,(endpoint_named_record h hz _ u).symm⟩
    · rintro ⟨u,rfl⟩; exact ⟨_,endpoint_named_record h hz _ u⟩
  · change N (.inl (pooledRoot c f))=_
    rw [pooledRoot_eq_endpoint]; exact (endpoint_name_read h X.1).1 _
  · have pair (b) (q : G.Left b × G.Right b) :
        namedPair S N (forgetBondPair (((endpointLeft h hz b).prodCongr (endpointRight h hz b)) q))=
        (G.record X.1 q.1.val,G.record X.1 q.2.val) := Prod.ext (endpoint_named_record h hz _ _) (endpoint_named_record h hz _ _)
    constructor
    · rintro ⟨_,⟨b,q,hq,rfl⟩,rfl⟩
      let E := (endpointLeft h hz b).prodCongr (endpointRight h hz b)
      obtain ⟨r,rfl⟩ := E.surjective q
      exact ⟨b,r,(mem_map' E.toEmbedding).mp hq,(pair b r).symm⟩
    · rintro ⟨b,q,hq,rfl⟩
      let E := (endpointLeft h hz b).prodCongr (endpointRight h hz b)
      exact ⟨_,⟨b,E q,mem_map_of_mem E.toEmbedding hq,rfl⟩,pair _ _⟩

end BRW.Simplified
