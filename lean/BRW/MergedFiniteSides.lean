module

public import BRW.MergedOccurs
public import BRW.MergedNamedEdges

@[expose] public section

/-! All possible retained sides on a single observation fibre, viewed as
finite sets of vertices of the original Gamma. This construction does
not select a representative hidden tree measurably as a function of
a continuous set of names. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer Colonies
variable {d : ℕ} [NeZero d] (hd : 2 ≤ d) (Z : MarkedInput d)

structure Good : Prop where
  names : Function.Injective Z.2.1
  localFinite : LocFin Z.1
  fibres : ∀ x, {C : Colon Z.1 | colonyBase 0 Z.1 C = x}.Finite
  sides : ∀ n, (rayRootKeys Z.1 n).Finite
  cuts : ∀ t, (retained hd Z t).Finite

theorem good_ae (p : CriticalOffspring) (h5 : 4 < d) :
    ∀ᵐ W ∂markedInputLaw p hd, Good hd W := by
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have hn : ∀ᵐ W ∂markedInputLaw p hd, Function.Injective W.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae (List ℕ)))
  have hπ : MeasurePreserving Prod.fst (markedInputLaw p hd) (spatialLaw p d) :=
    measurePreserving_fst (ν := auxLaw p hd)
  filter_upwards [hn,hπ.quasiMeasurePreserving.ae (locallyFinite_ae p h5 0),
    hπ.quasiMeasurePreserving.ae (finite_dimer_fibres p h5 0),
    hπ.quasiMeasurePreserving.ae (Recurrence.spatial_spine_root_sides_finite_ae p d),
    bounded_free_ray_cuts p hd] with W hi hl hf hs hc
  exact ⟨hi,hl,hf.2,fun n ↦ (hs n).image _,fun t ↦ (hc t).1⟩

theorem ray_bond_mem (hi : Function.Injective Z.2.1) {n : ℕ} (hn : externalRayStep Z.1 n) :
    namedRayBond Z n ∈ namedBoundary (sampledObservation hd Z) (rayRootNames Z n) := by
  let u : Particle Z.1.1 := ⟨spine Z.1.1 n,spine_mem_kestenTree _ _⟩
  let v : Particle Z.1.1 := ⟨spine Z.1.1 (n+1),spine_mem_kestenTree _ _⟩
  have hne : colonyOf 0 Z.1 u ≠ colonyOf 0 Z.1 v := fun he ↦ hn (congrArg (colonyBase 0 Z.1) he)
  have hpre : ¬spine Z.1.1 (n+1) <+: u.val := by
    intro he
    have := he.length_le
    simp [u] at this
  refine ⟨(rayRootNames_iff Z n hn hi u.property).mpr hpre,
    fun h ↦ (rayRootNames_iff Z n hn hi v.property).mp h (List.prefix_refl _),
    _,_,⟨colonyOf 0 Z.1 u,rfl⟩,⟨colonyOf 0 Z.1 v,rfl⟩,?_⟩
  exact tree_join (u := u) (v := v) (.inl ⟨_,rfl⟩) hne

def localVertices (t : ℕ) : Set (Colon Z.1) :=
  ⋃ x ∈ (latticeCube (0 : Site d) (2*(t:ℝ)) : Set (Site d)),
    {C | colonyBase 0 Z.1 C = base x}

variable {hd Z} (h : Good hd Z)

include h in
theorem Good.local_finite (t : ℕ) : (localVertices Z t).Finite :=
  (latticeCube _ _).finite_toSet.biUnion fun x _ ↦ h.fibres (base x)

def Good.candidates (t : ℕ) : Finset (Finset (Colon Z.1)) :=
  (h.local_finite t).toFinset.powerset.filter (fun A ↦
    gammaRoot Z.1 ∈ A ∧ A.card ≤ t ∧ Uncrossed (sampledObservation hd Z) (namedSide Z A) ∧
    (namedBoundary (sampledObservation hd Z) (namedSide Z A)).Nonempty)

theorem Good.conditions {t : ℕ} {A : Finset (Colon Z.1)} (hA : A ∈ h.candidates t) :
    gammaRoot Z.1 ∈ A ∧ A.card ≤ t ∧ Uncrossed (sampledObservation hd Z) (namedSide Z A) ∧
      (namedBoundary (sampledObservation hd Z) (namedSide Z A)).Nonempty :=
  (mem_filter.mp hA).2

variable {W : MarkedInput d}

theorem Good.find_side (g : Good hd W) (he : sampledObservation hd W = sampledObservation hd Z)
    {t n : ℕ} (hn : n ∈ retained hd W t) :
    ∃ A ∈ h.candidates t, namedSide Z A = rayRootNames W n := by
  let A := (h.local_finite t).toFinset.filter (fun C ↦ nameAt Z C ∈ rayRootNames W n)
  have eq : namedSide Z A = rayRootNames W n := by
    ext a
    constructor
    · rintro ⟨C,hC,rfl⟩
      exact (mem_filter.mp hC).2
    · intro ha
      obtain ⟨w,⟨hw,hs⟩,hnm⟩ := (ray_name_mem W n a).mp ha
      let x := position 0 W.1.2 w
      have hx := rayRootKeys_box W.1 n t (g.sides n) hn.2 w hw hs x rfl
      have hm : (a,base x) ∈ (sampledObservation hd Z).dimers := by
        rw [← he]
        exact (named_dimer_iff hd W _ _).mpr ⟨w,hw,hnm,rfl⟩
      obtain ⟨C,hC⟩ := hm
      have heq : nameAt Z C = a := congrArg Prod.fst hC
      exact ⟨C,mem_filter.mpr ⟨(h.local_finite t).mem_toFinset.mpr
        (Set.mem_iUnion₂.mpr ⟨x,hx,congrArg Prod.snd hC⟩),heq.symm ▸ ha⟩,heq⟩
  refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩,eq⟩
  have hr : wordName W [] = nameAt Z (gammaRoot Z.1) := congrArg MarkedObservation.rootName he
  rw [← namedSide_mem Z h.names,← namedSide_card Z h.names,eq,← he,← hr]
  have hcard : (rayRootNames W n).ncard = (rayRootKeys W.1 n).ncard :=
    Set.ncard_image_of_injective _ g.names
  rw [hcard]
  exact ⟨(ray_name_mem W n _).mpr ⟨[],⟨spine_mem_kestenTree _ 0,
    fun he ↦ by have := he.length_le; simp at this⟩,rfl⟩,
    hn.2,free_uncrossed hd W g.names hn.1,_,ray_bond_mem hd W g.names hn.1.1⟩

theorem Good.recover_time (g : Good hd W) {t : ℕ} {A : Finset (Colon Z.1)}
    (ha : A ∈ h.candidates t) (ho : W ∈ occurs hd (namedSide Z A)) :
    ∃ n ∈ retained hd W t, namedSide Z A = rayRootNames W n := by
  obtain ⟨n,hn,he⟩ := ho
  refine ⟨n,⟨hn,?_⟩,he.symm⟩
  have hcard : (rayRootNames W n).ncard = (rayRootKeys W.1 n).ncard :=
    Set.ncard_image_of_injective _ g.names
  rw [← hcard,he,namedSide_card Z h.names]
  exact (h.conditions ha).2.1

include h in
theorem Good.names_inj :
    Set.InjOn (rayRootNames Z) {n | freeRayStep hd Z n} := by
  intro i hi j hj he
  have he' := Set.image_injective.mpr h.names he
  rcases lt_trichotomy i j with hl|heq|hl
  · exact (Set.ssubset_iff_subset_ne.mp (rayRootKeys_strict Z.1 hl hi.1)).2 he' |>.elim
  · exact heq
  · exact (Set.ssubset_iff_subset_ne.mp (rayRootKeys_strict Z.1 hl hj.1)).2 he'.symm |>.elim

end BRW.Merged
