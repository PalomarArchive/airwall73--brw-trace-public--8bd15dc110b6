module

public import BRW.RecurrenceExchangeCylinders
public import BRW.RecurrenceQuotientEnds

@[expose] public section

/-! Detect a selected side using only the statuses of its boundary labels.
Unused natural-number vertex codes are excluded by a public support test.
All graph paths below are used in the proof of this criterion. Its statement
queries no retained edge strictly inside or outside the cut. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

/-- Root membership and absence of extraneous unused vertex codes. -/
def supportedSide (z : MarkedSample d) (A : Finset ℕ) : Prop :=
  (gamma W).root z ∈ A ∧ ∀ v ∈ A, v = (gamma W).root z ∨ ((gamma W).boundary z {v}).Nonempty

def retainedBoundary (z : MarkedSample d) (A : Finset ℕ) : Finset ℕ :=
  ((gamma W).boundary z A).filter (physicalFree W z)

/-- Same public side, with one specified retained crossing and a second
specified candidate (which may coincide with the first one). -/
def singleBoundaryEvent (A : Finset ℕ) (e f : ℕ) : Set (MarkedSample d) :=
  {z | supportedSide W z A ∧ f ∈ (gamma W).boundary z A ∧ retainedBoundary W z A = {e}}

private theorem joins_sym2 (E : ℕ × ℕ) (v w : ℕ) : Joins E v w ↔ s(E.1,E.2) = s(v,w) := by
  rw [Sym2.eq_iff]
  exact or_congr Prod.ext_iff Prod.ext_iff

private theorem reach_reverse {r : ℕ → ℕ → Prop} (hs : ∀ a b, r a b → r b a) {a b}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => rfl
  | tail _ hh ih => exact ih.head (hs _ _ hh)

private abbrev treeStep (z : MarkedSample d) :=
  LabelStep ((markedGraph W).ends z) (physicalFree W z)

private abbrev cutStep (z : MarkedSample d) (e : ℕ) :=
  LabelStep ((markedGraph W).ends z) (fun j ↦ physicalFree W z j ∧ j ≠ e)

private structure PhysicalSides (z : MarkedSample d) : Prop where
  ray_kept : ∀ n, physicalFree W z ((gamma W).rayEdge z n)
  exact_side : ∀ n v, v ∈ (gamma W).side z n ↔
    Relation.ReflTransGen (cutStep W z ((gamma W).rayEdge z n)) ((gamma W).root z) v
  spanning : ∀ v, ((gamma W).boundary z {v}).Nonempty →
    Relation.ReflTransGen (treeStep W z) ((gamma W).root z) v

private theorem physicalSides_ae (hd : 6 ≤ d) : ∀ᵐ z ∂markedLaw p d, PhysicalSides W z := by
  let G := markedGraph W
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  filter_upwards [markedGraph_coding_ae W hd, hπ.quasiMeasurePreserving.ae
    (finite_colonies_ae (0 : Site d) p (show 4 < d by omega)), hπ.quasiMeasurePreserving.ae
    (spatial_spine_root_sides_finite_ae p d)] with z hc hcol hroot
  obtain ⟨R,_,hk⟩ := hc
  have steps (K : Set ℕ) :
      LabelStep (G.ends z) (fun e ↦ e ∈ K ∧ physicalFree W z e) =
        FreeStep R.toCandidateRealization R.fixed K := by
    funext a b
    apply propext
    constructor
    · rintro ⟨e,⟨hK,he⟩,hab⟩
      exact ⟨e,hK,(hk e).mp he,(joins_sym2 ..).mp hab⟩
    · rintro ⟨e,hK,he,hab⟩
      exact ⟨e,⟨hK,(hk e).mpr he⟩,(joins_sym2 ..).mpr hab⟩
  have hall : treeStep W z = FreeStep R.toCandidateRealization R.fixed Set.univ := by
    simpa only [Set.mem_univ,true_and] using steps Set.univ
  have hcut (e : ℕ) : cutStep W z e = FreeStep R.toCandidateRealization R.fixed {j | j ≠ e} := by
    exact (congrArg (LabelStep (G.ends z)) (funext fun j ↦ propext
      (and_comm (a := physicalFree W z j) (b := j ≠ e)))).trans (steps {j | j ≠ e})
  have hlong : G.hasFreeRay z := by
    change LongPaths _ (treeStep W z)
    rw [hall]
    exact R.arbitrarily_long_free_paths (hcol _)
  have use : G.usable z = physicalFree W z :=
    funext fun e ↦ propext ⟨(· hlong),fun h _ ↦ h⟩
  have ray (n : ℕ) := (G.edge_spec z n).1 hlong
  have path (n : ℕ) : FreeStep R.toCandidateRealization R.fixed Set.univ
      (G.vertex z n) (G.vertex z (n+1)) := by
    rw [← hall]
    exact ⟨G.edge z n,ray n,(G.edge_spec z n).2⟩
  refine ⟨ray,?_,?_⟩
  · intro n v
    have without : G.without z n = cutStep W z (G.edge z n) := by
      unfold SampledGraph.without
      rw [use]
    have rs : G.rootSide z n = {x | Relation.ReflTransGen
        (FreeStep R.toCandidateRealization R.fixed {j | j ≠ G.edge z n}) (G.root z) x} := by
      rw [SampledGraph.rootSide,without,hcut]
    have he := (joins_sym2 ..).mp (G.edge_spec z n).2
    have hf := (hk _).mp (ray n)
    have hfin := R.finite_root_side_of_ray hroot _ (G.vertex_spec z).1 (G.vertex_spec z).2.1 path n _ hf he
    have hout : G.vertex z (n+1) ∉ G.rootSide z n := by
      intro hn
      have hc := G.vertex_in_rootSide z n
      rw [rs] at hc hn
      have hs (a b) (h : FreeStep R.toCandidateRealization R.fixed {j | j ≠ G.edge z n} a b) :
          FreeStep R.toCandidateRealization R.fixed {j | j ≠ G.edge z n} b a := by
        obtain ⟨j,hj,hf',hends⟩ := h
        exact ⟨j,hj,hf',hends.trans Sym2.eq_swap⟩
      have hab := (reach_reverse hs hc).trans hn
      have hba := reach_reverse hs hab
      apply R.bridges _ hf
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.1 ▸ h.2 ▸ hab
      · exact h.1 ▸ h.2 ▸ hba
    exact (G.side_exact z n (rs ▸ hfin) hout v).trans (by rw [SampledGraph.rootSide,without]; rfl)
  · rintro v ⟨e,he⟩
    have hends := ((gamma W).mem_boundary ..).mp he
    change ((G.ends z e).1 ∈ ({v} : Finset ℕ) ∧ (G.ends z e).2 ∉ ({v} : Finset ℕ)) ∨
      ((G.ends z e).2 ∈ ({v} : Finset ℕ) ∧ (G.ends z e).1 ∉ ({v} : Finset ℕ)) at hends
    simp only [Finset.mem_singleton] at hends
    have hne : (G.ends z e).1 ≠ (G.ends z e).2 := by rcases hends with h | h <;> grind
    obtain ⟨C,C',_,_,h₁,h₂⟩ := R.decode e hne
    rw [hall]
    rcases hends with h | h
    · exact (h₁.trans h.1) ▸ R.spanning C
    · exact (h₂.trans h.1) ▸ R.spanning C'

private theorem crossing_iff {z : MarkedSample d} {j v w : ℕ}
    (hj : Joins ((markedGraph W).ends z j) v w) (A : Finset ℕ) :
    j ∈ (gamma W).boundary z A ↔ (v ∈ A ∧ w ∉ A) ∨ (w ∈ A ∧ v ∉ A) := by
  rw [(gamma W).mem_boundary]
  change (((markedGraph W).ends z j).1 ∈ A ∧ ((markedGraph W).ends z j).2 ∉ A) ∨
    (((markedGraph W).ends z j).2 ∈ A ∧ ((markedGraph W).ends z j).1 ∉ A) ↔ _
  rcases hj with hj | hj
  · rw [hj]
  · rw [hj]
    exact or_comm

private theorem side_supported {z : MarkedSample d} (H : PhysicalSides W z) (n : ℕ) :
    supportedSide W z ((gamma W).side z n) := by
  refine ⟨(gamma W).root_inside z n,fun v hv ↦ ?_⟩
  have reach := (H.exact_side n v).mp hv
  induction reach with
  | refl => exact Or.inl rfl
  | @tail a b _ h ih =>
    by_cases eq : a = b
    · subst b
      exact ih hv
    · obtain ⟨j,_,hj⟩ := h
      exact Or.inr ⟨j,(crossing_iff W hj {b}).mpr (Or.inr ⟨by simp,by simpa using eq⟩)⟩

private theorem retained_boundary_of_side {z : MarkedSample d} (H : PhysicalSides W z) (n : ℕ) :
    retainedBoundary W z ((gamma W).side z n) = {(gamma W).rayEdge z n} := by
  let D := gamma W
  let A := D.side z n
  let e := D.rayEdge z n
  ext j
  simp only [retainedBoundary,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hc,hj⟩
    by_contra hne
    have grow (a b : ℕ) (hab : Joins ((markedGraph W).ends z j) a b) (ha : a ∈ A) : b ∈ A :=
      (H.exact_side n _).mpr (((H.exact_side n _).mp ha).tail ⟨j,⟨hj,hne⟩,hab⟩)
    rcases (D.mem_boundary ..).mp hc with h | h
    · exact h.2 (grow _ _ (Or.inl rfl) h.1)
    · exact h.2 (grow _ _ (Or.inr rfl) h.1)
  · rintro rfl
    exact ⟨(crossing_iff W ((markedGraph W).edge_spec z n).2 A).mpr
      (Or.inl ⟨D.ray_inside z n,D.ray_outside z n⟩),H.ray_kept n⟩

private theorem first_exit {z : MarkedSample d} {A : Finset ℕ} (hr : (gamma W).root z ∈ A) :
    ∃ n, (gamma W).rayVertex z n ∈ A ∧ (gamma W).rayVertex z (n+1) ∉ A := by
  let D := gamma W
  have ex : ∃ i, D.rayVertex z i ∉ A := by
    by_contra! hall
    have inj : Function.Injective (fun i : ℕ ↦ (⟨D.rayVertex z i,hall i⟩ : A)) :=
      fun _ _ h ↦ D.ray_injective z (congrArg Subtype.val h)
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) (Finite.of_injective _ inj)
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => exact False.elim (h (he ▸ D.ray_start z ▸ hr))
  | succ n =>
    refine ⟨n,not_not.mp (Nat.find_min ex (show n < Nat.find ex by omega)),he ▸ h⟩

private theorem side_of_only_exit {z : MarkedSample d} (H : PhysicalSides W z) {A : Finset ℕ}
    (hA : supportedSide W z A) {e : ℕ} (hB : retainedBoundary W z A = {e}) :
    ∃ n, (gamma W).side z n = A ∧ (gamma W).rayEdge z n = e := by
  let D := gamma W
  let G := markedGraph W
  have only {j} (hc : j ∈ D.boundary z A) (hj : physicalFree W z j) : j = e :=
    Finset.mem_singleton.mp (hB ▸ (show j ∈ retainedBoundary W z A from Finset.mem_filter.mpr ⟨hc,hj⟩))
  obtain ⟨n,hin,hout⟩ := first_exit W hA.1
  have joins := (G.edge_spec z n).2
  have he : D.rayEdge z n = e :=
    only ((crossing_iff W joins A).mpr (Or.inl ⟨hin,hout⟩)) (H.ray_kept n)
  have same {j a b} (hj : physicalFree W z j) (hne : j ≠ e) (hab : Joins (G.ends z j) a b) :
      a ∈ A ↔ b ∈ A := by
    have hn := fun hc ↦ hne (only hc hj)
    rw [crossing_iff W hab A] at hn
    tauto
  have avoid {v} (h : Relation.ReflTransGen (cutStep W z (D.rayEdge z n)) (D.root z) v) : v ∈ A := by
    induction h with
    | refl => exact hA.1
    | tail _ hh ih =>
      obtain ⟨j,⟨hj,hn⟩,hab⟩ := hh
      exact (same hj (he ▸ hn) hab).mp ih
  have inside {v} (h : Relation.ReflTransGen (treeStep W z) (D.root z) v) :
      v ∈ A → v ∈ D.side z n := by
    induction h with
    | refl => exact fun _ ↦ D.root_inside z n
    | @tail a b _ hh ih =>
      intro hb
      obtain ⟨j,hj,hab⟩ := hh
      by_cases hje : j = D.rayEdge z n
      · subst j
        have eqs := ((joins_sym2 ..).mp hab).symm.trans ((joins_sym2 ..).mp joins)
        rcases Sym2.eq_iff.mp eqs with h | h
        · rw [h.2] at hb
          exact (hout hb).elim
        · rw [h.2]
          exact D.ray_inside z n
      · have ha := (same hj (he ▸ hje) hab).mpr hb
        exact (H.exact_side n _).mpr (((H.exact_side n _).mp (ih ha)).tail ⟨j,⟨hj,hje⟩,hab⟩)
  refine ⟨n,Finset.ext fun v ↦ ⟨fun hv ↦ avoid ((H.exact_side n v).mp hv),fun hv ↦ ?_⟩,he⟩
  rcases hA.2 v hv with rfl | hactive
  · exact D.root_inside z n
  · exact inside (H.spanning v hactive) hv

/-- Almost surely, all root-side and ray-index queries for a fixed pair
are decidable from public geometry and the finite retained boundary. -/
theorem cutPairEvent_iff_singleBoundary_ae (hd : 6 ≤ d) :
    ∀ᵐ z ∂markedLaw p d, ∀ A e f, z ∈ cutPairEvent W A e f ↔ z ∈ singleBoundaryEvent W A e f := by
  filter_upwards [physicalSides_ae W hd] with z H A e f
  constructor
  · rintro ⟨⟨n,rfl,rfl⟩,hf⟩
    exact ⟨side_supported W H n,hf,retained_boundary_of_side W H n⟩
  · rintro ⟨hs,hf,hb⟩
    exact ⟨side_of_only_exit W H hs hb,hf⟩

private theorem measure_singleBoundary (hd : 6 ≤ d) (S : Set (MarkedSample d)) (A : Finset ℕ) (e f : ℕ) :
    markedLaw p d (S ∩ cutPairEvent W A e f) = markedLaw p d (S ∩ singleBoundaryEvent W A e f) := by
  apply measure_congr
  filter_upwards [cutPairEvent_iff_singleBoundary_ae W hd] with z hz
  exact propext (and_congr_right fun _ ↦ hz A e f)

/-- The remaining single-edge probability identity. At a supported public
side, query only which of its finitely many boundary labels are retained. -/
def SingleBoundaryBalance : Prop :=
  ∀ (A : Finset ℕ) (e f : ℕ), e < f → ∀ s : Set (PublicData d), PublicCylinder s →
    markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ singleBoundaryEvent W A e f) =
    markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ singleBoundaryEvent W A f e)

theorem publicUniformExchange_iff_singleBoundaryBalance (hd : 6 ≤ d) :
    PublicUniformExchange W (gamma W) ↔ SingleBoundaryBalance W := by
  rw [publicUniformExchange_iff_cutPairCylinderBalance]
  unfold CutPairCylinderBalance SingleBoundaryBalance
  simp_rw [measure_singleBoundary W hd]

/-- Public geometry specifies the entire finite boundary `B`. The only
hidden test is a prescribed singleton pattern on those fixed labels. -/
def boundaryPattern (A B : Finset ℕ) (e : ℕ) : Set (MarkedSample d) :=
  {z | supportedSide W z A ∧ (gamma W).boundary z A = B ∧ B.filter (physicalFree W z) = {e}}

private theorem boundary_fibre_public (A B : Finset ℕ) :
    MeasurableSet[observedSpace W] {z | (gamma W).boundary z A = B} :=
  (gamma_observable W).boundary A (measurableSet_singleton _)

theorem measurableSet_boundaryPattern (A B : Finset ℕ) (e : ℕ) :
    MeasurableSet (boundaryPattern W A B e) := by
  let D := gamma W
  have hm := observedSpace_le W (measurable_observe W)
  have hv (v : ℕ) : MeasurableSet[observedSpace W]
      {z | v = D.root z ∨ (D.boundary z {v}).Nonempty} :=
    (measurableSet_eq_fun measurable_const (gamma_observable W).root).union
      ((gamma_observable W).boundary {v} (Set.to_countable {B : Finset ℕ | B.Nonempty}).measurableSet)
  have hs : MeasurableSet[observedSpace W] {z | supportedSide W z A} := by
    change MeasurableSet[observedSpace W] ({z | D.root z ∈ A} ∩ {z | ∀ v ∈ A, _})
    refine ((gamma_observable W).root A.measurableSet).inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ hv v
  have hfilter : Measurable (fun z ↦ B.filter (physicalFree W z)) := by
    apply measurable_finset_iff.mpr
    intro j
    simp only [Finset.mem_filter]
    apply measurableSet_setOfPred.mp
    exact (MeasurableSet.const _).inter (measurableSet_physicalFree W (measurable_observe W) j)
  exact (hm _ hs).inter ((hm _ (boundary_fibre_public W A B)).inter (hfilter (measurableSet_singleton _)))

private theorem stratum_mass (hd : 6 ≤ d) (S : Set (MarkedSample d)) (A B : Finset ℕ) (e f : ℕ) :
    markedLaw p d ((S ∩ cutPairEvent W A e f) ∩ {z | (gamma W).boundary z A = B}) =
      if e ∈ B ∧ f ∈ B then markedLaw p d (S ∩ boundaryPattern W A B e) else 0 := by
  by_cases h : e ∈ B ∧ f ∈ B
  · rw [ite_eq_left h]
    apply measure_congr
    filter_upwards [cutPairEvent_iff_singleBoundary_ae W hd] with z hz
    apply propext
    constructor
    · rintro ⟨⟨hs,hp⟩,hB⟩
      change (gamma W).boundary z A = B at hB
      obtain ⟨hA,_,hu⟩ := (hz A e f).mp hp
      exact ⟨hs,hA,hB,by simpa only [retainedBoundary,hB] using hu⟩
    · rintro ⟨hs,hA,hB,hu⟩
      exact ⟨⟨hs,(hz A e f).mpr ⟨hA,hB ▸ h.2,by simpa only [retainedBoundary,hB] using hu⟩⟩,hB⟩
  · rw [ite_eq_right h,← measure_empty (μ := markedLaw p d)]
    apply measure_congr
    filter_upwards [cutPairEvent_iff_singleBoundary_ae W hd] with z hz
    apply propext
    refine ⟨?_,False.elim⟩
    rintro ⟨⟨_,hp⟩,hB⟩
    obtain ⟨_,hf,hs⟩ := (hz A e f).mp hp
    have he : e ∈ retainedBoundary W z A := hs ▸ Finset.mem_singleton_self e
    exact h ⟨hB ▸ (Finset.mem_filter.mp he).1,hB ▸ hf⟩

/-- Open finite-pattern input. Both labels lie in the *specified* finite
candidate list. On its public geometry stratum only the physical tree
indicators at the labels in `B` are inspected. -/
def FixedBoundaryBalance : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s →
      markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ boundaryPattern W A B e) =
      markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ boundaryPattern W A B f)

theorem publicUniformExchange_iff_fixedBoundaryBalance (hd : 6 ≤ d) :
    PublicUniformExchange W (gamma W) ↔ FixedBoundaryBalance W := by
  constructor
  · intro h A B e f he hf _ s hs
    let obs := fun z : MarkedSample d ↦ observe z W
    obtain ⟨b,hb,eq⟩ := MeasurableSpace.measurableSet_comap.mp (boundary_fibre_public W A B)
    have swap := (publicUniformExchange_iff_cutPairLaw W).mp h A e f
    have masses := congrArg (fun μ : Measure (PublicData d) ↦ μ (s ∩ b)) swap
    simp only [cutPairLaw_apply W _ _ _ (hs.measurable.inter hb), Set.preimage_inter, eq] at masses
    have reorder (T U V : Set (MarkedSample d)) : T ∩ U ∩ V = T ∩ V ∩ U := by
      ext
      simp only [Set.mem_inter_iff]
      tauto
    rw [reorder, stratum_mass W hd,ite_eq_left ⟨he,hf⟩] at masses
    rw [reorder (obs ⁻¹' s) _ (cutPairEvent W A f e),stratum_mass W hd,ite_eq_left ⟨hf,he⟩] at masses
    exact masses
  · intro h
    apply (publicUniformExchange_iff_cutPairCylinderBalance W).mpr
    intro A e f hef s hs
    let S := (fun z : MarkedSample d ↦ observe z W) ⁻¹' s
    have expand (j l : ℕ) : markedLaw p d (S ∩ cutPairEvent W A j l) =
        ∑' B : Finset ℕ, markedLaw p d ((S ∩ cutPairEvent W A j l) ∩ {z | (gamma W).boundary z A = B}) := by
      let E (B : Finset ℕ) := (S ∩ cutPairEvent W A j l) ∩ {z | (gamma W).boundary z A = B}
      have union : (⋃ B, E B) = S ∩ cutPairEvent W A j l := by
        ext z
        exact ⟨fun hz ↦ (Set.mem_iUnion.mp hz).elim fun _ hx ↦ hx.1,
          fun hz ↦ Set.mem_iUnion.mpr ⟨_,hz,rfl⟩⟩
      have dis : Pairwise (fun B C ↦ Disjoint (E B) (E C)) := by
        intro B C hn
        exact Set.disjoint_left.mpr fun _ hb hc ↦ hn (hb.2.symm.trans hc.2)
      exact (congrArg (markedLaw p d) union).symm.trans (measure_iUnion (μ := markedLaw p d) dis (fun B ↦
        (((measurable_observe W) hs.measurable).inter (measurableSet_cutPairEvent W A j l)).inter
          (observedSpace_le W (measurable_observe W) _ (boundary_fibre_public W A B))))
    rw [expand e f,expand f e]
    apply tsum_congr
    intro B
    rw [stratum_mass W hd,stratum_mass W hd]
    by_cases he : e ∈ B <;> by_cases hf : f ∈ B <;> simp [he,hf]
    exact h A B e f he hf hef s hs

end BRW.Recurrence

#print axioms BRW.Recurrence.cutPairEvent_iff_singleBoundary_ae
#print axioms BRW.Recurrence.measurableSet_boundaryPattern
#print axioms BRW.Recurrence.publicUniformExchange_iff_singleBoundaryBalance
#print axioms BRW.Recurrence.publicUniformExchange_iff_fixedBoundaryBalance
