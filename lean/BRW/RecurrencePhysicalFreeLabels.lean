module

public import BRW.RecurrencePublicCandidates
public import BRW.RecurrenceMeasurableObservation

@[expose] public section

/-! A hidden free label is detected by a countable search for adjacent
particles at its two public endpoint slots. Different fixed components
ensure that both incidences of the witnessing tree edge were free. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

def physicalFree (z : MarkedSample d) (e : ℕ) : Prop :=
  (PublicData.endpoints (observe z W) e).1 ≠ (PublicData.endpoints (observe z W) e).2 ∧
    ∃ w v : List ℕ, w ∈ kestenTree z.1.1 ∧ v ∈ kestenTree z.1.1 ∧ addressAdj w v ∧
      endQuery p z w (PublicData.slot d (Nat.unpair e).1) ∧
      endQuery p z v (PublicData.slot d (Nat.unpair e).2)

theorem measurableSet_physicalFree (hm : Measurable (fun z : MarkedSample d ↦ observe z W)) (e : ℕ) :
    MeasurableSet {z : MarkedSample d | physicalFree W z e} := by
  have hEnds := (PublicData.measurable_endpoints e).comp hm
  have hNon := (measurableSet_eq_fun (measurable_fst.comp hEnds) (measurable_snd.comp hEnds)).compl
  change MeasurableSet ({z : MarkedSample d | _} ∩ {z : MarkedSample d | ∃ (w v : List ℕ), _})
  apply MeasurableSet.inter hNon
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun v ↦ (measurableSet_actualAddress w).inter
    ((measurableSet_actualAddress v).inter ((MeasurableSet.const _).inter
      ((measurable_endQuery p (measurableSet_representsAddress p) w _).inter
        (measurable_endQuery p (measurableSet_representsAddress p) v _))))

namespace SampleNames

variable {z : MarkedSample d} (H : SampleNames p z)

theorem physicalFree_iff (hf : ∀ C : MarkedColony p z,
    {D | Relation.ReflTransGen (FrozenStep (fixedAt W z)) C D}.Finite) (e : ℕ) :
    physicalFree W z e ↔ IsFreeLabel (H.realization W hf) (fixedAt W z) e := by
  have hfit (u : Particle z.1.1) (a : ℕ) : endQuery p z u.val (PublicData.slot d a) ↔
      H.colonySlot (colonyOf 0 z.1 (marking p z) u) = a :=
    (endQuery_iff p z u _).trans (H.fits_iff _ a)
  constructor
  · rintro ⟨hn,w,v,hw,hv,ha,h₁,h₂⟩
    obtain ⟨t⟩ := H.labelWitnessOfNonloop W e hn
    let u : Particle z.1.1 := ⟨w,hw⟩
    let u' : Particle z.1.1 := ⟨v,hv⟩
    have he : Nat.unpair e = (H.colonySlot t.left,H.colonySlot t.right) :=
      (congrArg Nat.unpair t.label_eq).symm.trans (Nat.unpair_pair ..)
    have hL := H.colonySlot_injective (((hfit u _).mp h₁).trans (congrArg Prod.fst he))
    have hR := H.colonySlot_injective (((hfit u' _).mp h₂).trans (congrArg Prod.snd he))
    have hn' : H.component W (colonyOf 0 z.1 (marking p z) u) ≠
        H.component W (colonyOf 0 z.1 (marking p z) u') := by simpa only [hL,hR] using t.distinct
    let b : ColonyTreeBond z.1 (marking p z) :=
      ⟨u,u',ha, fun hh ↦ hn' (congrArg (H.component W) hh)⟩
    refine ⟨b, fun h ↦ hn' ((H.components_iff W _ _).mpr (.single ⟨b,h,rfl⟩)), ?_⟩
    change H.originalPair W e = some s(colonyOf 0 z.1 (marking p z) u,colonyOf 0 z.1 (marking p z) u')
    rw [hL,hR]
    exact t.original
  · rintro ⟨b,_,hb⟩
    change H.originalPair W e = some b.pair at hb
    have hne : (PublicData.endpoints (observe z W) e).1 ≠ (PublicData.endpoints (observe z W) e).2 := by
      intro he
      rw [H.unused W e he] at hb
      contradiction
    obtain ⟨t⟩ := H.labelWitnessOfNonloop W e hne
    have he : Nat.unpair e = (H.colonySlot t.left,H.colonySlot t.right) :=
      (congrArg Nat.unpair t.label_eq).symm.trans (Nat.unpair_pair ..)
    have ht := (congrArg Prod.fst he).symm
    have ht' := (congrArg Prod.snd he).symm
    rcases Sym2.eq_iff.mp (Option.some.inj (t.original.symm.trans hb)) with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨hne,b.near.val,b.far.val,b.near.property,b.far.property,b.adjacent,
        (hfit b.near _).mpr (hl ▸ ht), (hfit b.far _).mpr (hr ▸ ht')⟩
    · exact ⟨hne,b.far.val,b.near.val,b.far.property,b.near.property,b.adjacent.symm,
        (hfit b.far _).mpr (hl ▸ ht), (hfit b.near _).mpr (hr ▸ ht')⟩

end SampleNames
end BRW.Recurrence