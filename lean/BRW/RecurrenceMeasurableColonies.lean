module

public import BRW.RecurrenceColonyMarks

@[expose] public section

/-! Measurable address-level tests for buds, membership in one contracted
colony, and selection of its least-code core representative. -/

noncomputable section

open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence

/-- Reachability is a countable union of events specifying finite paths. -/
private def stepsOfLength {V : Type*} (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, stepsOfLength r n a c ∧ r c b

private theorem reachable_iff_length {V : Type*} {r : V → V → Prop} {a b : V} :
    Relation.ReflTransGen r a b ↔ ∃ n, stepsOfLength r n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, _, hn, h⟩
  · rintro ⟨n, h⟩
    induction n generalizing b with
    | zero => exact h ▸ Relation.ReflTransGen.refl
    | succ n ih => obtain ⟨c, hc, hb⟩ := h; exact (ih hc).tail hb

theorem measurableSet_reachable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]
    (r : Ω → V → V → Prop) (h : ∀ a b, MeasurableSet {ω | r ω a b}) (a b : V) :
    MeasurableSet {ω | Relation.ReflTransGen (r ω) a b} := by
  have hm (n : ℕ) (x y : V) : MeasurableSet {ω | stepsOfLength (r ω) n x y} := by
    induction n generalizing x y with
    | zero => by_cases hx : x = y <;> simp [stepsOfLength, hx]
    | succ n ih =>
      simp only [stepsOfLength, Set.ofPred_exists, Set.ofPred_and]
      exact MeasurableSet.iUnion fun c ↦ (ih x c).inter (h c y)
  simp only [reachable_iff_length, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ hm n a b

open Colonies

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (z : MarkedSample d)

def addressAdj (u v : List ℕ) : Prop :=
  (∃ j : ℕ, v = u ++ [j]) ∨ (∃ j : ℕ, u = v ++ [j])

/-- Bud test on a fixed address. The address itself must separately be
present when interpreting the test as a statement about particles. -/
def rawBud (w : List ℕ) : Prop :=
  w ≠ [] ∧ (marking p z).heads w = true ∧ kestenDegree z.1.1 w = (marking p z).k ∧
    ∀ v : List ℕ, v ∈ kestenTree z.1.1 → addressAdj w v →
      position 0 z.1.2 v = position 0 z.1.2 w - unit (0 : Fin d)

theorem rawBud_iff (w : List ℕ) (hw : w ∈ kestenTree z.1.1) :
    rawBud p z w ↔ IsBud 0 z.1 (marking p z) ⟨w, hw⟩ := by
  constructor
  · rintro ⟨hn, hh, hk, h⟩
    exact ⟨hn, hh, hk, fun v hv ↦ h v.val v.property hv⟩
  · rintro ⟨hn, hh, hk, h⟩
    exact ⟨hn, hh, hk, fun v hv he ↦ h ⟨v,hv⟩ he⟩

omit [NeZero d] in
theorem measurableSet_actualAddress (w : List ℕ) :
    MeasurableSet {z : MarkedSample d | w ∈ kestenTree z.1.1} :=
  (measurable_fst.comp measurable_fst) (measurableSet_mem_kestenTree w)

theorem measurableSet_rawBud (w : List ℕ) :
    MeasurableSet {z : MarkedSample d | rawBud p z w} := by
  have hheads : Measurable (fun z : MarkedSample d ↦ (marking p z).heads w) :=
    (measurable_pi_apply w).comp (measurable_fst.comp measurable_snd)
  have hk : Measurable (fun z : MarkedSample d ↦ kestenDegree z.1.1 w) :=
    (measurable_kestenDegree w).comp (measurable_fst.comp measurable_fst)
  have hsite (v : List ℕ) : Measurable (fun z : MarkedSample d ↦ position 0 z.1.2 v) :=
    (measurable_position 0 v).comp (measurable_snd.comp measurable_fst)
  have hn : MeasurableSet {z : MarkedSample d | ∀ v : List ℕ,
      v ∈ kestenTree z.1.1 → addressAdj w v →
      position 0 z.1.2 v = position 0 z.1.2 w - unit (0 : Fin d)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v ↦ (measurableSet_actualAddress v).imp
      ((MeasurableSet.const _).imp (measurableSet_eq_fun (hsite v) ((hsite w).sub measurable_const)))
  exact (MeasurableSet.const _).inter ((hheads (measurableSet_singleton true)).inter
    ((measurableSet_eq_fun hk measurable_const).inter hn))

def rawContractedEdge (u v : List ℕ) : Prop :=
  u ∈ kestenTree z.1.1 ∧ v ∈ kestenTree z.1.1 ∧ addressAdj u v ∧ (rawBud p z u ∨ rawBud p z v)

private theorem measurableSet_rawEdge (u v : List ℕ) :
    MeasurableSet {z : MarkedSample d | rawContractedEdge p z u v} :=
  (measurableSet_actualAddress u).inter ((measurableSet_actualAddress v).inter
    ((MeasurableSet.const _).inter ((measurableSet_rawBud p u).union (measurableSet_rawBud p v))))

/-- Both addresses exist and their particles lie in the same bud contraction class. -/
def sameClass (w v : List ℕ) : Prop :=
  ∃ (hw : w ∈ kestenTree z.1.1) (hv : v ∈ kestenTree z.1.1),
    colonyOf 0 z.1 (marking p z) ⟨w,hw⟩ = colonyOf 0 z.1 (marking p z) ⟨v,hv⟩

theorem sameClass_iff_reachable (w v : List ℕ) :
    sameClass p z w v ↔ w ∈ kestenTree z.1.1 ∧ Relation.ReflTransGen (rawContractedEdge p z) w v := by
  let edge := ContractedEdge 0 z.1 (marking p z)
  let _ : Std.Symm edge := ⟨fun u v h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  constructor
  · rintro ⟨hw,hv,h⟩
    have hs := Quot.eqvGen_exact (r := edge) h
    rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hs
    refine ⟨hw, Relation.ReflTransGen.lift Subtype.val (fun a b he ↦ ?_) _ _ hs⟩
    exact ⟨a.property, b.property, he.1,
      he.2.imp ((rawBud_iff p z _ _).mpr) ((rawBud_iff p z _ _).mpr)⟩
  · rintro ⟨hw, h⟩
    induction h with
    | refl => exact ⟨hw, hw, rfl⟩
    | tail _ he ih =>
      obtain ⟨hw', hu, hclass⟩ := ih
      refine ⟨hw', he.2.1, hclass.trans (Quot.sound ⟨he.2.2.1, ?_⟩)⟩
      exact he.2.2.2.imp ((rawBud_iff p z _ _).mp) ((rawBud_iff p z _ _).mp)

theorem measurableSet_sameClass (w v : List ℕ) :
    MeasurableSet {z : MarkedSample d | sameClass p z w v} := by
  simp only [sameClass_iff_reachable, Set.ofPred_and]
  exact (measurableSet_actualAddress w).inter
    (measurableSet_reachable (rawContractedEdge p) (measurableSet_rawEdge p) w v)

/-- The core address chosen to represent the actual class of `w`. -/
def RepresentsAddress (w r : List ℕ) : Prop :=
  ∃ hw : w ∈ kestenTree z.1.1, selectedAddress z.1 (marking p z)
    (colonyOf 0 z.1 (marking p z) ⟨w,hw⟩) = r

private theorem represents_iff (w r : List ℕ) :
    RepresentsAddress p z w r ↔ sameClass p z w r ∧ ¬ rawBud p z r ∧
      ∀ v : List ℕ, sameClass p z w v → ¬ rawBud p z v →
        Encodable.encode r ≤ Encodable.encode v := by
  constructor
  · rintro ⟨hw, rfl⟩
    let m := marking p z
    let C := colonyOf 0 z.1 m ⟨w,hw⟩
    let r := selectedParticle z.1 m C
    have hc : IsCore 0 z.1 m r := selectedParticle_core z.1 m C
    have hr : colonyOf 0 z.1 m r = C := selectedParticle_colony z.1 m C
    refine ⟨⟨hw, r.property, hr.symm⟩, fun hb ↦ hc ((rawBud_iff p z r.val r.property).mp hb), ?_⟩
    rintro v ⟨_, hv, hcv⟩ hnb
    exact selectedAddress_min z.1 m C ⟨v,hv⟩ (fun hb ↦ hnb ((rawBud_iff p z v hv).mpr hb)) hcv.symm
  · rintro ⟨⟨hw, hr, hwc⟩, hn, hmin⟩
    let C := colonyOf 0 z.1 (marking p z) ⟨w,hw⟩
    let u := selectedParticle z.1 (marking p z) C
    have hu : colonyOf 0 z.1 (marking p z) u = C := selectedParticle_colony ..
    refine ⟨hw, Encodable.encode_injective (le_antisymm ?_ ?_)⟩
    · exact selectedAddress_min _ _ C ⟨r,hr⟩ (fun hb ↦ hn ((rawBud_iff p z _ hr).mpr hb)) hwc.symm
    · apply hmin u.val ⟨hw, u.property, hu.symm⟩
      exact fun hb ↦ selectedParticle_core z.1 (marking p z) C ((rawBud_iff p z _ u.property).mp hb)

theorem measurableSet_representsAddress (w r : List ℕ) :
    MeasurableSet {z : MarkedSample d | RepresentsAddress p z w r} := by
  have h (v : List ℕ) := (measurableSet_sameClass p (d := d) w v).imp
    ((measurableSet_rawBud p v).compl.imp (MeasurableSet.const (Encodable.encode r ≤ Encodable.encode v)))
  simp only [represents_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_sameClass p w r).inter ((measurableSet_rawBud p r).compl.inter (MeasurableSet.iInter h))

end BRW.Recurrence
