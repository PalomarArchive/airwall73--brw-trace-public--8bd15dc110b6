module

public import BRW.MergedStarPathLaw
public import BRW.MergedEndpointPosterior

@[expose] public section

/-! A common full-measure event for all finite stars and edges in
(4.6), including the zero case away from the boundary. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified.Segment

variable [ambientStar : StarDimension]

structure Regular (p : CriticalOffspring) (D : Observations starDim) : Prop where
  geom : Geometry D
  loc : Local D
  path : ∀ᵐ x ∂posterior p D, Spine D x
  dis : intensity p D = Measure.sum (fun n ↦ (posterior p D).map (mark n))
  exchange : ConditionalLaw (intensity p) D

theorem regular (p : CriticalOffspring) : ∀ᵐ D ∂observationLaw p, Regular p D := by
  filter_upwards [local_ae p, post_ae (realized p),posterior_data p,intensity_eq p,
    endpoint_conditional p] with D hl hg hd hi he
  obtain ⟨x,hx,ho⟩ := (hg.and hd).exists
  have geom : Geometry D := ho ▸ hx.geometry
  refine ⟨geom,hl,?_,hi,he⟩
  filter_upwards [hg,hd] with y hy h
  exact h ▸ hy.spine

def event (A : Finset Name) (U : Set (NamedEdge starDim)) : Set Sample :=
  {x | ∃ n, sideAt x n = (A : Set Name) ∧ edgeAt x n ∈ U}

def eventMark (A : Finset Name) (U : Set (NamedEdge starDim)) : Set CutMark :=
  {m | m.rootSide = (A : Set Name) ∧ m.edge ∈ U}

theorem measurable_event {A : Finset Name} {U : Set (NamedEdge starDim)}
    (h : MeasurableSet (eventMark A U)) : MeasurableSet (event A U) := by
  unfold event
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ measurable_mark n h

theorem measurable_occ (A : Finset Name) :
    MeasurableSet (eventMark A (Set.univ : Set (NamedEdge starDim))) :=
  (measurable_mark_side A.finite_toSet).inter MeasurableSet.univ

theorem measurable_single (A : Finset Name) (e : NamedEdge starDim) :
    MeasurableSet (eventMark A {e}) :=
  (measurable_mark_side A.finite_toSet).inter (measurable_mark_edge e)

variable {p : CriticalOffspring} {D : Observations starDim} (r : Regular p D)

include r in
theorem Regular.event_mass (A : Finset Name) (U : Set (NamedEdge starDim))
    (hm : MeasurableSet (eventMark A U)) :
    posterior p D (event A U) = intensity p D (eventMark A U) := by
  rw [r.dis,Measure.sum_apply _ hm,← lintegral_indicator_one (measurable_event hm)]
  have h n : Measurable ((mark n ⁻¹' eventMark A U).indicator (1 : Sample → ℝ≥0∞)) :=
    measurable_one.indicator (measurable_mark n hm)
  simp_rw [Measure.map_apply (measurable_mark _) hm,
    ← lintegral_indicator_one (measurable_mark _ hm)]
  rw [← lintegral_tsum (fun n ↦ (h n).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [r.path] with x hx
  by_cases he : x ∈ event A U
  · obtain ⟨n,hn⟩ := he
    rw [tsum_eq_single n, Set.indicator_of_mem (show x ∈ event A U from ⟨n,hn⟩),
      Set.indicator_of_mem (show x ∈ mark n ⁻¹' eventMark A U from hn)]
    intro m hmn
    apply Set.indicator_of_notMem
    intro hh
    exact hmn (hx.nested.injective (hh.1.trans hn.1.symm))
  · rw [Set.indicator_of_notMem he]
    exact (ENNReal.tsum_eq_zero.mpr fun n ↦ Set.indicator_of_notMem
      (show x ∉ mark n ⁻¹' eventMark A U from fun hn ↦ he ⟨n,hn⟩) _).symm

def weight (p : CriticalOffspring) (D : Observations starDim) (A : Finset Name) :=
  (alpha (intensity p) D A).toReal

include r in
theorem Regular.occurs (A : Finset Name) :
    (posterior p D).real (event A Set.univ) = weight p D A := by
  rw [measureReal_def,r.event_mass A Set.univ (measurable_occ A)]
  simp [eventMark,weight,alpha]

theorem Regular.joint_eq (A : Finset Name) (ha : (A : Set Name) ⊆ Prod.fst '' D.stars)
    (e : D.pairs) :
    (posterior p D).real (event A {e.val}) * cutSign ends A e.val =
      weight p D A * (net r.geom).cutCurrent A e := by
  change _ = _ * ((D.conductance e.val : ℝ) / (net r.geom).kappa A * cutSign ends A e.val)
  by_cases hc : cutSign ends A e.val = 0
  · simp [hc]
  have he : e.val ∈ crossing D A := ⟨e.property,(cut_sign A _).mp hc⟩
  rw [measureReal_def,r.event_mass A {e.val} (measurable_single A e.val)]
  change (joint (intensity p) D A e.val).toReal * _ = _
  rw [(r.exchange _ A.finite_toSet ha).2 _ he,cut_conductance r.geom,
    ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal ((net r.geom).kappa_nonneg A),mul_assoc]
  rfl

include r in
theorem Regular.no_edge (A : Finset Name) (e : NamedEdge starDim) (he : e ∉ crossing D A) :
    posterior p D (event A {e}) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [r.path] with x hx
  rintro ⟨n,hs,hf⟩
  apply he
  have hc := hx.cross n
  rw [hs,show edgeAt x n = e from hf] at hc
  exact hc

end BRW.Merged.Star
