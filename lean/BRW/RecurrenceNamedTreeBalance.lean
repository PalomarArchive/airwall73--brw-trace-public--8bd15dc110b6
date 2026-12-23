module

public import BRW.RecurrenceNamedCut
public import BRW.RecurrenceSingleBoundaryEdge

@[expose] public section

/-! Localize the balance to two specified finite named trees. The finite
set B refers to edges of the contracted network. We enclose all their
*original* endpoints so that every hidden query can be read from one
finite, uncontracted tree. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Recurrence
open Colonies NamedCut
variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

namespace NamedCut

private def readName : Unit ⊕ Name → ℝ := Sum.elim (fun _ ↦ -1) Subtype.val
private theorem read_inj : Function.Injective readName := by
  rintro (a | a) (b | b) h
  · rfl
  · change (-1 : ℝ) = b.val at h
    linarith [b.property.1]
  · change (a : ℝ) = -1 at h
    linarith [a.property.1]
  · exact congrArg Sum.inr (Subtype.ext h)

omit [NeZero d] in
private theorem read_meas (a : ℕ) :
    Measurable (fun q : PublicData d ↦ readName (PublicData.nameAt q a)) :=
  ((measurable_const.sumElim measurable_subtype_coe : Measurable readName)).comp
    ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst))

omit [NeZero d] in
private theorem present_meas (a : ℕ) : MeasurableSet {q : PublicData d | PublicData.present q a} := by
  change MeasurableSet {q : PublicData d | PublicData.nameAt q a = .inl ()}ᶜ
  simpa only [read_inj.eq_iff] using
    (measurableSet_eq_fun (read_meas (d := d) a) (measurable_const (a := readName (.inl ())))).compl

omit [NeZero d] in
private theorem root_meas : Measurable (PublicData.rootSlot (d := d)) := by
  let R (q : PublicData d) (a : ℕ) := (PublicData.slot d a).1 = 0 ∧
    PublicData.nameAt q a = .inr q.2.2.1
  have hm (a : ℕ) : MeasurableSet {q : PublicData d | R q a} := by
    apply (MeasurableSet.const _).inter
    change MeasurableSet {q : PublicData d | PublicData.nameAt q a = .inr q.2.2.1}
    have h : Measurable (fun q : PublicData d ↦ readName (.inr q.2.2.1)) :=
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    simpa only [read_inj.eq_iff] using measurableSet_eq_fun (read_meas a) h
  apply measurable_find
  intro a
  change MeasurableSet {q : PublicData d | R q a ∨ (¬∃ b, R q b) ∧ a = 0}
  have hex : MeasurableSet {q : PublicData d | ∃ b, R q b} := by
    rw [Set.ofPred_exists]; exact MeasurableSet.iUnion hm
  exact (hm a).union (hex.compl.inter (MeasurableSet.const _))

def slots (B : Finset ℕ) : Finset ℕ := B.biUnion fun j ↦ endpoints j j

def selected (B : Finset ℕ) (C : NamedCut) : Set (MarkedSample d) :=
  {z | First (fun D ↦ D.Fits (observe z W) (bond p z) (slots B)) C}

private theorem allm {X I : Type*} [MeasurableSpace X] [Countable I] {P : I → X → Prop}
    (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]; exact MeasurableSet.iInter h

private theorem measurable_fits (Q : Finset ℕ) (C : NamedCut) :
    MeasurableSet {z : MarkedSample d | C.Fits (observe z W) (bond p z) Q} := by
  let obs := measurable_observe W
  have present (a : ℕ) := obs (present_meas a)
  unfold Fits
  refine (obs (root_meas C.inside.measurableSet)).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((measurable_bond ..).inter ?_)))))
  · exact allm fun a ↦ (MeasurableSet.const _).imp
      ((show MeasurableSet {z : MarkedSample d | PublicData.present (observe z W) a} from present a).imp
        (MeasurableSet.const _))
  · exact allm fun a ↦ (MeasurableSet.const _).imp (present a)
  · exact allm fun a ↦ (MeasurableSet.const _).imp (allm fun b ↦
      (MeasurableSet.const _).imp ((measurable_bond (p := p) a b).imp (MeasurableSet.const _)))

theorem measurable_selected (B : Finset ℕ) (C : NamedCut) : MeasurableSet (selected W B C) := by
  apply (measurable_fits W (slots B) C).inter
  exact allm fun D ↦ (measurable_fits W _ D).imp (MeasurableSet.const _)

/-- All physical colony bonds induced on the chart, before forest contraction. -/
def internal (C : NamedCut) (z : MarkedSample d) : Finset ℕ :=
  ((C.inside ×ˢ C.inside).image (fun ab ↦ Nat.pair ab.1 ab.2)).filter fun j ↦
    (Nat.unpair j).1 < (Nat.unpair j).2 ∧ bond p z (Nat.unpair j).1 (Nat.unpair j).2

theorem mem_internal (C : NamedCut) (z : MarkedSample d) (j : ℕ) :
    j ∈ internal (p := p) C z ↔ (Nat.unpair j).1 ∈ C.inside ∧ (Nat.unpair j).2 ∈ C.inside ∧
      (Nat.unpair j).1 < (Nat.unpair j).2 ∧ bond p z (Nat.unpair j).1 (Nat.unpair j).2 := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, Nat.pair a b = j := ⟨_,_,Nat.pair_unpair j⟩
  simp [internal,Nat.pair_eq_pair,Finset.mem_image,and_assoc]

private theorem measurable_internal (C : NamedCut) :
    Measurable (internal (p := p) (d := d) C) := by
  apply measurable_finset_iff.mpr
  intro j
  apply measurableSet_setOfPred.mp
  simp_rw [mem_internal]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurable_bond ..)))

theorem selected_unique_ae (hd : 4 < d) (B : Finset ℕ) :
    ∀ᵐ z ∂markedLaw p d, ∃! C, z ∈ selected W B C := by
  have hp : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  filter_upwards [sampleNames_ae p hd,hp.quasiMeasurePreserving.ae
    (finite_colonies_ae (0 : Site d) p hd),hp.quasiMeasurePreserving.ae
    (spatial_spine_root_sides_finite_ae p d)] with z H hf hr
  exact existsUnique_first (exists_fits W H (slots B) (hf _) hr)

/-- Public part of the original boundary test. -/
def gate (A B : Finset ℕ) (s : Set (PublicData d)) : Set (MarkedSample d) :=
  {z | observe z W ∈ s ∧ supportedSide W z A ∧ (gamma W).boundary z A = B}

def treeCell (A B : Finset ℕ) (s : Set (PublicData d)) (C : NamedCut) (T : Finset ℕ) :
    Set (MarkedSample d) := gate W A B s ∩ selected W B C ∩ {z | internal (p := p) C z = T}

theorem gate_meas (A B : Finset ℕ) {s : Set (PublicData d)} (hs : MeasurableSet s) :
    MeasurableSet (gate W A B s) := by
  let D := gamma W
  have lift := observedSpace_le W (measurable_observe W)
  have v (j : ℕ) : MeasurableSet[observedSpace W]
      {z | j = D.root z ∨ (D.boundary z {j}).Nonempty} :=
    (measurableSet_eq_fun measurable_const (gamma_observable W).root).union
      ((gamma_observable W).boundary {j} (Set.to_countable {b : Finset ℕ | b.Nonempty}).measurableSet)
  have hA : MeasurableSet[observedSpace W] {z | supportedSide W z A} := by
    apply ((gamma_observable W).root A.measurableSet).inter
    let _ := observedSpace W
    exact allm fun j ↦ (MeasurableSet.const _).imp (v j)
  exact (measurable_observe W hs).inter ((lift _ hA).inter
    (lift _ ((gamma_observable W).boundary A (measurableSet_singleton _))))

theorem treeCell_meas (A B : Finset ℕ) {s : Set (PublicData d)} (hs : MeasurableSet s)
    (C : NamedCut) (T : Finset ℕ) : MeasurableSet (treeCell W A B s C T) :=
  ((gate_meas W A B hs).inter (measurable_selected W B C)).inter
    ((measurable_internal C) (measurableSet_singleton _))

private theorem crossing_data {A B : Finset ℕ} {z : MarkedSample d}
    (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B) {j : ℕ} (hj : j ∈ B) :
    let a := (Nat.unpair j).1
    let b := (Nat.unpair j).2
    (PublicData.endpoints (observe z W) j).1 ≠ (PublicData.endpoints (observe z W) j).2 ∧
    a < b ∧ (lattice d).Adj (PublicData.slot d a).1 (PublicData.slot d b).1 ∧
      PublicData.present (observe z W) a ∧ PublicData.present (observe z W) b := by
  have cross := ((gamma W).mem_boundary z A j).mp (hB ▸ hj)
  have en : (markedGraph W).ends z j = PublicData.endpoints (observe z W) j := ite_eq_left hv
  have hn : (PublicData.endpoints (observe z W) j).1 ≠ (PublicData.endpoints (observe z W) j).2 := by
    -- A crossing separates the endpoints.
    change (((markedGraph W).ends z j).1 ∈ A ∧ ((markedGraph W).ends z j).2 ∉ A) ∨
      (((markedGraph W).ends z j).2 ∈ A ∧ ((markedGraph W).ends z j).1 ∉ A) at cross
    rw [en] at cross
    grind
  let a := (Nat.unpair j).1
  let b := (Nat.unpair j).2
  have good : a < b ∧ (lattice d).Adj (PublicData.slot d a).1 (PublicData.slot d b).1 ∧
      PublicData.present (observe z W) a ∧ PublicData.present (observe z W) b := by
    by_contra h
    have hh : PublicData.endpoints (observe z W) j = (0,0) := ite_eq_right h
    exact hn (hh ▸ rfl)
  exact ⟨hn,good⟩

/-- At a fitting chart the public candidate boundary reads its full physical
pattern directly from the finite named tree. -/
private theorem read_boundary {A B : Finset ℕ} {z : MarkedSample d} {C : NamedCut}
    (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B)
    (hc : z ∈ selected W B C) : B.filter (physicalFree W z) = B ∩ internal (p := p) C z := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_inter,mem_internal]
  apply and_congr_right
  intro hj
  obtain ⟨hn,good⟩ := crossing_data W hv hB hj
  let a := (Nat.unpair j).1
  let b := (Nat.unpair j).2
  have ha : a ∈ slots B := Finset.mem_biUnion.mpr ⟨j,hj,by simp [a,endpoints]⟩
  have hb : b ∈ slots B := Finset.mem_biUnion.mpr ⟨j,hj,by simp [b,endpoints]⟩
  have fit := hc.1
  exact ⟨fun h ↦ ⟨fit.2.1 _ ha good.2.2.1,fit.2.1 _ hb good.2.2.2,
    good.1,good.1.ne,h.2⟩,fun h ↦ ⟨hn,h.2.2.2.2⟩⟩

/-- The actual selector used in the mass expansion agrees across two
samples when the public record agrees and the edited bonds are internal
to the occupied boundary slots. Both the near and far slot of the mark
belong to its key. -/
theorem selected_switch {A B : Finset ℕ} {z z' : MarkedSample d}
    (obs : observe z W = observe z' W)
    (same : ∀ a b, (a ∉ slots B ∨ b ∉ slots B) → (bond p z a b ↔ bond p z' a b))
    (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B) (C : NamedCut) :
    z ∈ selected W B C ↔ z' ∈ selected W B C := by
  change First (fun D ↦ D.Fits (observe z W) (bond p z) (slots B)) C ↔
    First (fun D ↦ D.Fits (observe z' W) (bond p z') (slots B)) C
  rw [← obs]
  have active (a) (ha : a ∈ slots B) : PublicData.present (observe z W) a := by
    obtain ⟨j,hj,ht⟩ := Finset.mem_biUnion.mp ha
    have good := (crossing_data W hv hB hj).2.2.2
    simp only [endpoints,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with h | h | h | h <;> subst a <;> first | exact good.1 | exact good.2
  simp_rw [fits_congr same active]

/-- The residual local comparison fixes the full finite named forest F
left by the deletion, the single outgoing bond, and the public test. -/
def NamedTreeComparison : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ), e ∈ B → f ∈ B → e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ), Disjoint F B →
      markedLaw p d (treeCell W A B s C (insert e F)) =
      markedLaw p d (treeCell W A B s C (insert f F))

private theorem expand_mass (hd : 6 ≤ d) (A B : Finset ℕ) (j : ℕ) (hj : j ∈ B)
    (s : Set (PublicData d)) (hs : MeasurableSet s) :
    markedLaw p d ((fun z ↦ observe z W) ⁻¹' s ∩ boundaryPattern W A B j) =
      ∑' i : NamedCut × {F : Finset ℕ // Disjoint F B},
        markedLaw p d (treeCell W A B s i.1 (insert j i.2.val)) := by
  let E (i : NamedCut × {F : Finset ℕ // Disjoint F B}) := treeCell W A B s i.1 (insert j i.2.val)
  have huniq := selected_unique_ae W (show 4 < d by omega) B
  have union : ((fun z ↦ observe z W) ⁻¹' s ∩ boundaryPattern W A B j) =ᵐ[markedLaw p d] ⋃ i, E i := by
    filter_upwards [huniq,viable_ae p d hd W] with z hu hv
    apply propext
    constructor
    · rintro ⟨hz,ha,hB,hj'⟩
      obtain ⟨C,hc,_⟩ := hu
      let T := internal (p := p) C z
      have hT : B ∩ T = {j} := (read_boundary W hv hB hc).symm.trans hj'
      let F := T \ B
      have eq : T = insert j F := by
        ext k
        have hk := Finset.ext_iff.mp hT k
        have hx := Finset.ext_iff.mp hT j
        simp only [Finset.mem_inter,Finset.mem_singleton] at hk hx
        simp only [F,Finset.mem_insert,Finset.mem_sdiff]
        grind
      exact Set.mem_iUnion.mpr ⟨⟨C,⟨F,Finset.sdiff_disjoint⟩⟩,⟨⟨hz,ha,hB⟩,hc⟩,eq⟩
    · rintro hz
      obtain ⟨⟨C,F⟩,⟨⟨hz,ha,hB⟩,hc⟩,ht⟩ := Set.mem_iUnion.mp hz
      refine ⟨hz,ha,hB,(read_boundary W hv hB hc).trans ?_⟩
      change internal (p := p) C z = insert j F.val at ht
      rw [ht]
      ext k
      have hdis : k ∈ F.val → k ∉ B := fun hk ↦ Finset.disjoint_left.mp F.property hk
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      grind
  rw [measure_congr union]
  apply measure_iUnion
  · intro i l hne
    apply Set.disjoint_left.mpr
    intro z hi hl
    have hu := existsUnique_first (P := fun D ↦ D.Fits (observe z W) (bond p z) (slots B)) ⟨i.1,hi.1.2.1⟩
    apply hne
    have eqC := hu.unique hi.1.2 hl.1.2
    apply Prod.ext eqC
    apply Subtype.ext
    have eqT : insert j i.2.val = insert j l.2.val := hi.2.symm.trans (eqC.symm ▸ hl.2)
    have hn (F : {F : Finset ℕ // Disjoint F B}) : j ∉ F.val :=
      fun h ↦ Finset.disjoint_left.mp F.property h hj
    have eq := congrArg (fun T : Finset ℕ ↦ T.erase j) eqT
    simpa [hn] using eq
  · intro i
    exact (((gate_meas W A B hs).inter (measurable_selected W B i.1)).inter
      ((measurable_internal i.1) (measurableSet_singleton _)))

theorem fixedBoundaryBalance_of_namedTreeComparison (hd : 6 ≤ d) (h : NamedTreeComparison W) :
    FixedBoundaryBalance W := by
  intro A B e f he hf hef s hs
  rw [expand_mass W hd A B e he s hs.measurable,expand_mass W hd A B f hf s hs.measurable]
  exact tsum_congr fun i ↦ h A B e f he hf hef s hs i.1 i.2.val i.2.property

end NamedCut
end BRW.Recurrence

#print axioms BRW.Recurrence.NamedCut.selected_switch
#print axioms BRW.Recurrence.NamedCut.selected_unique_ae
#print axioms BRW.Recurrence.NamedCut.fixedBoundaryBalance_of_namedTreeComparison
