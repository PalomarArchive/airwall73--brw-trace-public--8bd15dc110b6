module

public import BRW.RecurrenceObservableGeometry

@[expose] public section

/-! Identification of observed site/rank slots with the actual colonies and
of the observed fixed marks with contracted tree bonds. -/

noncomputable section

open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {z : MarkedSample d}
abbrev MarkedColony (p : CriticalOffspring) (z : MarkedSample d) := Colony 0 z.1 (marking p z)

/-- The two almost sure properties needed to decode the observed names. -/
structure SampleNames (p : CriticalOffspring) (z : MarkedSample d) : Prop where
  finite : ∀ x, (namesAtSite p z x).Finite
  injective : Function.Injective (colonyName p z)

theorem sampleNames_ae (p : CriticalOffspring) (hd : 4 < d) :
    ∀ᵐ z ∂markedLaw p d, SampleNames p z := by
  filter_upwards [finite_namesAtSite_ae p hd, colonyNames_injective_ae p] with z hf hi
  exact ⟨hf,hi⟩

namespace SampleNames

variable (H : SampleNames p z)

def fits (C : MarkedColony p z) (a : ℕ) : Prop :=
  colonySite 0 z.1 (marking p z) C = (PublicData.slot d a).1 ∧
    rankedName p z (PublicData.slot d a).1 (PublicData.slot d a).2 = .inr (colonyName p z C)

include H in
theorem exists_slot (C : MarkedColony p z) : ∃ a, fits C a := by
  let x := colonySite 0 z.1 (marking p z) C
  obtain ⟨i, hi⟩ := (rankedName_lists p z (H.finite x) (colonyName p z C)).mpr ⟨C,rfl,rfl⟩
  exact ⟨(PublicData.slot d).symm (x,i), by simpa only [fits, Equiv.apply_symm_apply] using (show colonySite 0 z.1 (marking p z) C = x ∧ _ from ⟨rfl,hi⟩)⟩

def colonySlot (C : MarkedColony p z) : ℕ := (H.exists_slot C).choose

theorem slot_spec (C : MarkedColony p z) : fits C (H.colonySlot C) := (H.exists_slot C).choose_spec

include H in
private theorem rank_injective {x : Site d} {i j : ℕ} {name : Name}
    (hi : rankedName p z x i = .inr name) (hj : rankedName p z x j = .inr name) : i = j := by
  unfold rankedName at hi hj
  rw [dite_eq_left (H.finite x)] at hi hj
  split at hi
  · split at hj
    · exact congrArg Fin.val (((H.finite x).toFinset.orderIsoOfFin rfl).injective
        (Subtype.ext (Sum.inr.inj (hi.trans hj.symm))))
    · contradiction
  · contradiction

theorem fits_iff (C : MarkedColony p z) (a : ℕ) : fits C a ↔ H.colonySlot C = a := by
  constructor
  · intro h
    obtain ⟨hs, hs'⟩ := H.slot_spec C
    apply (PublicData.slot d).injective
    apply Prod.ext (hs.symm.trans h.1)
    rw [hs.symm] at hs'
    have hn := h.2
    rw [← h.1] at hn
    exact H.rank_injective hs' hn
  · rintro rfl
    exact H.slot_spec C

theorem colonySlot_injective : Function.Injective H.colonySlot := by
  intro C C' h
  have h₁ := (H.slot_spec C).2
  rw [h] at h₁
  exact H.injective (Sum.inr.inj (h₁.symm.trans (H.slot_spec C').2))

variable (W : BudWeights p d)

theorem present_iff (a : ℕ) : PublicData.present (observe z W) a ↔ ∃ C, H.colonySlot C = a := by
  change rankedName p z (PublicData.slot d a).1 (PublicData.slot d a).2 ≠ .inl () ↔ _
  constructor
  · intro h
    generalize hname : rankedName p z (PublicData.slot d a).1 (PublicData.slot d a).2 = nm at h
    cases nm with
    | inl u => exact (h rfl).elim
    | inr u =>
      obtain ⟨C, hx, hC⟩ := (rankedName_lists p z (H.finite _) u).mp ⟨_,hname⟩
      exact ⟨C, (H.fits_iff C a).mp ⟨hx, hC ▸ hname⟩⟩
  · rintro ⟨C,rfl⟩
    rw [(H.slot_spec C).2]
    simp

theorem rootSlot_eq : PublicData.rootSlot (observe z W) =
    H.colonySlot (colonyOf 0 z.1 (marking p z) (Colonies.root z.1.1)) := by
  let C := colonyOf 0 z.1 (marking p z) (Colonies.root z.1.1)
  have hx : colonySite 0 z.1 (marking p z) C = 0 :=
    (colonySite_core 0 z.1 (marking p z) (root_isCore 0 z.1 (marking p z))).trans (position_nil 0 z.1.2)
  have hb := H.slot_spec C
  have he : ∃ a, (PublicData.slot d a).1 = 0 ∧ PublicData.nameAt (observe z W) a = .inr (colonyName p z C) :=
    ⟨_, hb.1.symm.trans hx, hb.2⟩
  obtain ⟨ha,hn⟩ := PublicData.rootSlot_matches he
  exact ((H.fits_iff C _).mp ⟨hx.trans ha.symm, hn⟩).symm

private def flipBond (b : ColonyTreeBond z.1 (marking p z)) : ColonyTreeBond z.1 (marking p z) :=
  ⟨b.far,b.near,b.adjacent.symm,b.apart.symm⟩

private theorem directed_iff (C D : MarkedColony p z) :
    (observe z W).2.1 (PublicData.slot d (H.colonySlot C)) (PublicData.slot d (H.colonySlot D)) = true ↔
      ∃ b : ColonyTreeBond z.1 (marking p z),
        colonyOf 0 z.1 (marking p z) b.near = C ∧ colonyOf 0 z.1 (marking p z) b.far = D ∧
        b.nearIncidence ∈ fixedAt W z _ := by
  change decide (∃ b : ColonyTreeBond z.1 (marking p z), fits (colonyOf 0 z.1 (marking p z) b.near)
    (H.colonySlot C) ∧ fits (colonyOf 0 z.1 (marking p z) b.far) (H.colonySlot D) ∧ _) = true ↔ _
  simp only [decide_eq_true_eq, H.fits_iff, H.colonySlot_injective.eq_iff]

theorem fixedStep_iff (C D : MarkedColony p z) :
    PublicData.fixedStep (observe z W) (H.colonySlot C) (H.colonySlot D) ↔ FrozenStep (fixedAt W z) C D := by
  change (_ ∧ _ ∧ ((observe z W).2.1 _ _ = true ∨ (observe z W).2.1 _ _ = true)) ↔ _
  rw [H.directed_iff W C D, H.directed_iff W D C]
  have hfrom (A B : MarkedColony p z) (b : ColonyTreeBond z.1 (marking p z))
      (ha : colonyOf 0 z.1 (marking p z) b.near = A) (hb : colonyOf 0 z.1 (marking p z) b.far = B)
      (hf : b.nearIncidence ∈ fixedAt W z _) : FrozenStep (fixedAt W z) A B :=
    ⟨b, Or.inl hf, Sym2.eq_iff.mpr (Or.inl ⟨ha,hb⟩)⟩
  constructor
  · rintro ⟨_,_,⟨b,ha,hb,hf⟩ | ⟨b,ha,hb,hf⟩⟩
    · exact hfrom C D b ha hb hf
    · obtain ⟨v,hv,he⟩ := hfrom D C b ha hb hf
      exact ⟨v,hv,he.trans Sym2.eq_swap⟩
  · rintro ⟨b,hf,he⟩
    refine ⟨(H.present_iff W _).mpr ⟨C,rfl⟩, (H.present_iff W _).mpr ⟨D,rfl⟩, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hf with hn | hf
    · exact Or.inl ⟨b,ha,hb,hn⟩
    · exact Or.inr ⟨flipBond b,hb,ha,hf⟩
    · exact Or.inr ⟨b,ha,hb,hn⟩
    · exact Or.inl ⟨flipBond b,hb,ha,hf⟩

def component (C : MarkedColony p z) := PublicData.componentCode (observe z W) (H.colonySlot C)

theorem components_iff (C D : MarkedColony p z) : H.component W C = H.component W D ↔
    Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D := by
  rw [component, component, PublicData.componentCode_eq_iff]
  constructor
  · intro h
    generalize hx : H.colonySlot D = x at h
    induction h generalizing D with
    | refl => exact (H.colonySlot_injective hx).symm ▸ Relation.ReflTransGen.refl
    | @tail a b h hab ih =>
      obtain ⟨A,hA⟩ := (H.present_iff W a).mp hab.1
      exact (ih A hA).tail ((H.fixedStep_iff W A D).mp (hA ▸ hx ▸ hab))
  · intro h
    exact Relation.ReflTransGen.lift H.colonySlot (fun A B ↦ (H.fixedStep_iff W A B).mpr) _ _ h

abbrev rawEnds (e : ℕ) := PublicData.endpoints (observe z W) e

/-- This witness fixes the ordering by original slots before contraction. -/
structure LabelWitness (e : ℕ) where
  left : MarkedColony p z
  right : MarkedColony p z
  sorted : H.colonySlot left < H.colonySlot right
  label_eq : Nat.pair (H.colonySlot left) (H.colonySlot right) = e
  adj : (lattice d).Adj (colonySite 0 z.1 (marking p z) left) (colonySite 0 z.1 (marking p z) right)
  distinct : H.component W left ≠ H.component W right

namespace LabelWitness

variable {H W} {e : ℕ} (t : H.LabelWitness W e)

theorem ends : rawEnds (z := z) W e = (H.component W t.left,H.component W t.right) := by
  apply (congrArg (rawEnds (z := z) W) t.label_eq.symm).trans
  exact PublicData.endpoints_pair t.sorted
    (by simpa only [← (H.slot_spec t.left).1, ← (H.slot_spec t.right).1] using t.adj)
    ((H.present_iff W _).mpr ⟨_,rfl⟩) ((H.present_iff W _).mpr ⟨_,rfl⟩)

theorem pair_unique (u : H.LabelWitness W e) : s(t.left,t.right) = s(u.left,u.right) := by
  obtain ⟨h,h'⟩ := Nat.pair_eq_pair.mp (t.label_eq.trans u.label_eq.symm)
  exact Sym2.eq_iff.mpr (Or.inl ⟨H.colonySlot_injective h,H.colonySlot_injective h'⟩)

theorem label_unique {f : ℕ} (u : H.LabelWitness W f) (h : s(t.left,t.right) = s(u.left,u.right)) : e = f := by
  rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [← t.label_eq, ← u.label_eq, ha, hb]
  · exact False.elim ((Nat.lt_asymm t.sorted) (by simpa only [ha,hb] using u.sorted))

end LabelWitness

theorem labelWitnessOfNonloop (e : ℕ) (hne : (rawEnds (z := z) W e).1 ≠ (rawEnds (z := z) W e).2) :
    Nonempty (H.LabelWitness W e) := by
  let a := (Nat.unpair e).1
  let b := (Nat.unpair e).2
  have hi : a < b ∧ (lattice d).Adj (PublicData.slot d a).1 (PublicData.slot d b).1 ∧
      PublicData.present (observe z W) a ∧ PublicData.present (observe z W) b := by
    by_contra hh
    apply hne
    have hzero : rawEnds (z := z) W e = (0,0) := by
      exact ite_eq_right hh
    rw [hzero]
  obtain ⟨C,hC⟩ := (H.present_iff W a).mp hi.2.2.1
  obtain ⟨D,hD⟩ := (H.present_iff W b).mp hi.2.2.2
  have hp := PublicData.endpoints_pair hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  rw [Nat.pair_unpair] at hp
  refine ⟨⟨C,D,by simpa only [hC,hD] using hi.1, by simp [hC,hD,a,b], ?_, ?_⟩⟩
  · simpa only [(H.slot_spec C).1,(H.slot_spec D).1,hC,hD] using hi.2.1
  · change PublicData.componentCode _ _ ≠ PublicData.componentCode _ _
    rw [hC,hD]
    simpa only [rawEnds, hp] using hne

def originalPair (e : ℕ) : Option (Sym2 (MarkedColony p z)) :=
  if h : Nonempty (H.LabelWitness W e) then some s(h.some.left,h.some.right) else none

theorem LabelWitness.original {e : ℕ} (t : H.LabelWitness W e) : H.originalPair W e = some s(t.left,t.right) := by
  rw [originalPair, dite_eq_left (show Nonempty (H.LabelWitness W e) from ⟨t⟩)]
  exact congrArg some (LabelWitness.pair_unique _ t)

theorem unused (e : ℕ) (h : (rawEnds (z := z) W e).1 = (rawEnds (z := z) W e).2) : H.originalPair W e = none := by
  apply dite_eq_right
  rintro ⟨t⟩
  exact t.distinct (by simpa only [t.ends] using h)

theorem decode (e : ℕ) (hne : (rawEnds (z := z) W e).1 ≠ (rawEnds (z := z) W e).2) :
    ∃ C D, H.originalPair W e = some s(C,D) ∧
      (lattice d).Adj (colonySite 0 z.1 (marking p z) C) (colonySite 0 z.1 (marking p z) D) ∧
      H.component W C = (rawEnds (z := z) W e).1 ∧ H.component W D = (rawEnds (z := z) W e).2 := by
  obtain ⟨t⟩ := H.labelWitnessOfNonloop W e hne
  exact ⟨_,_,t.original,t.adj,(congrArg Prod.fst t.ends).symm,(congrArg Prod.snd t.ends).symm⟩

theorem duplicate_free : Set.InjOn (H.originalPair W) {e | (rawEnds (z := z) W e).1 ≠ (rawEnds (z := z) W e).2} := by
  intro e he f hf hh
  obtain ⟨s⟩ := H.labelWitnessOfNonloop W e he
  obtain ⟨t⟩ := H.labelWitnessOfNonloop W f hf
  rw [s.original,t.original] at hh
  exact s.label_unique t (Option.some.inj hh)

theorem candidate (C D : MarkedColony p z)
    (ha : (lattice d).Adj (colonySite 0 z.1 (marking p z) C) (colonySite 0 z.1 (marking p z) D))
    (hc : H.component W C ≠ H.component W D) :
    ∃ e, H.originalPair W e = some s(C,D) ∧
      s((rawEnds (z := z) W e).1,(rawEnds (z := z) W e).2) = s(H.component W C,H.component W D) := by
  rcases lt_trichotomy (H.colonySlot C) (H.colonySlot D) with h | h | h
  · let t : H.LabelWitness W (Nat.pair (H.colonySlot C) (H.colonySlot D)) := ⟨C,D,h,rfl,ha,hc⟩
    exact ⟨_,t.original, by rw [t.ends]⟩
  · exact (hc (congrArg (H.component W) (H.colonySlot_injective h))).elim
  · let t : H.LabelWitness W (Nat.pair (H.colonySlot D) (H.colonySlot C)) := ⟨D,C,h,rfl,ha.symm,hc.symm⟩
    exact ⟨_,t.original.trans (congrArg some Sym2.eq_swap), by rw [t.ends]; exact Sym2.eq_swap⟩

include H in
def realization (hf : ∀ C : MarkedColony p z,
    {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite) :
    CandidateRealization 0 z.1 (marking p z) (fun e ↦ (rawEnds (z := z) W e).1) (fun e ↦ (rawEnds (z := z) W e).2)
      (PublicData.rootCode (observe z W)) where
  component := H.component W
  root_component := congrArg (PublicData.componentCode _) (H.rootSlot_eq W).symm
  finite_components := by
    intro v
    by_cases he : ∃ C, H.component W C = v
    · obtain ⟨C,rfl⟩ := he
      exact (hf C).subset fun D h ↦ (H.components_iff W C D).mp h.symm
    · exact Set.finite_empty.subset fun C h ↦ (he ⟨C,h⟩).elim
  originalPair := H.originalPair W
  candidate := H.candidate W

omit [NeZero d] in
private theorem adjacent_mem_nbr {x y : Site d} (h : (lattice d).Adj x y) :
    y ∈ LatticeProb.nbrFinset x := by
  obtain ⟨i, h | h⟩ := h
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩

include H in
private theorem finite_at_site (x : Site d) :
    {C : MarkedColony p z | colonySite 0 z.1 (marking p z) C = x}.Finite := by
  apply ((H.finite x).preimage H.injective.injOn).subset
  intro C h
  exact ⟨C,h,rfl⟩

include H in
theorem locally_finite (hf : ∀ C : MarkedColony p z,
    {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite) (v : ℕ) :
    ∃ N : ℕ, ∀ e : ℕ, N ≤ e → ¬ PublicData.atVertex (observe z W) v e := by
  let K := H.realization W hf
  let A := {C : MarkedColony p z | H.component W C = v}
  have hA : A.Finite := K.finite_components v
  let neighbors (C : MarkedColony p z) :=
    ⋃ x ∈ (LatticeProb.nbrFinset (colonySite 0 z.1 (marking p z) C) : Set (Site d)),
      {D : MarkedColony p z | colonySite 0 z.1 (marking p z) D = x}
  have hN (C : MarkedColony p z) : (neighbors C).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun x _ ↦ H.finite_at_site x
  let ranked (C D : MarkedColony p z) := Nat.pair (H.colonySlot C) (H.colonySlot D)
  let labels (C : MarkedColony p z) :=
    ranked C '' neighbors C ∪ (fun D ↦ ranked D C) '' neighbors C
  have hL (C : MarkedColony p z) : (labels C).Finite := ((hN C).image _).union ((hN C).image _)
  have hAll := hA.biUnion (fun C _ ↦ hL C)
  obtain ⟨N,hN'⟩ := hAll.toFinset.exists_nat_subset_range
  refine ⟨N,fun e he ha ↦ ?_⟩
  obtain ⟨t⟩ := H.labelWitnessOfNonloop W e ha.2
  have hnbr (C D : MarkedColony p z) (h : (lattice d).Adj
      (colonySite 0 z.1 (marking p z) C) (colonySite 0 z.1 (marking p z) D)) : D ∈ neighbors C :=
    Set.mem_iUnion₂.mpr ⟨_,adjacent_mem_nbr h,rfl⟩
  have hm : e ∈ ⋃ C ∈ A, labels C := by
    rcases ha.1 with hl | hr
    · exact Set.mem_iUnion₂.mpr ⟨t.left,(congrArg Prod.fst t.ends).symm.trans hl,
        Or.inl ⟨t.right,hnbr _ _ t.adj,t.label_eq⟩⟩
    · exact Set.mem_iUnion₂.mpr ⟨t.right,(congrArg Prod.snd t.ends).symm.trans hr,
        Or.inr ⟨t.left,hnbr _ _ t.adj.symm,t.label_eq⟩⟩
  exact (Nat.not_lt_of_ge he) (Finset.mem_range.mp (hN' (hAll.mem_toFinset.mpr hm)))
end SampleNames
end BRW.Recurrence