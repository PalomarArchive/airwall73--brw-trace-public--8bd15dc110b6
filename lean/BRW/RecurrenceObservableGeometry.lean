module

public import BRW.RecurrenceObservation
public import BRW.RecurrenceMeasurableColonies
public import BRW.RecurrenceWiredConstruction
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! A fixed numerical coding of the observed candidate network. A vertex code
is the least site/rank slot in its revealed fixed component. A candidate label
codes its original, ordered-by-slot pair, so contraction keeps parallel edges
distinct. All these numerical coordinates are measurable functions of the
public record, including when the observed graph has infinite components. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Recurrence

/-- A finite, possibly empty, simple path with the specified starting vertex. -/
def ValidPath (o : ℕ) (r : ℕ → ℕ → Prop) (l : List ℕ) : Prop :=
  (∀ a ∈ l.head?, a = o) ∧ l.Nodup ∧ l.IsChain r

theorem measurableSet_validPath {Ω : Type*} [MeasurableSpace Ω] (o : Ω → ℕ)
    (r : Ω → ℕ → ℕ → Prop) (ho : Measurable o) (hr : ∀ a b, MeasurableSet {ω | r ω a b})
    (l : List ℕ) : MeasurableSet {ω | ValidPath (o ω) (r ω) l} := by
  have hc (s : List ℕ) : MeasurableSet {ω | s.IsChain (r ω)} := by
    induction s with
    | nil => simp
    | cons a s ih =>
      cases s with
      | nil => simp
      | cons b s =>
        simp only [List.isChain_cons_cons, Set.ofPred_and]
        exact (hr a b).inter ih
  refine MeasurableSet.inter ?_ ((MeasurableSet.const l.Nodup).inter (hc l))
  change MeasurableSet {ω | ∀ a ∈ l.head?, a = o ω}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun measurable_const ho
namespace PublicData

variable {d : ℕ}

/-- Chosen once per dimension, independently of every sampled tree and name. -/
def slot (d : ℕ) : ℕ ≃ Site d × ℕ := nonempty_equiv_of_countable.some

def realName : Unit ⊕ Name → ℝ := Sum.elim (fun _ ↦ -1) Subtype.val

theorem realName_injective : Function.Injective realName := by
  rintro (a | a) (b | b) h
  · rfl
  · change (-1 : ℝ) = b.val at h
    linarith [b.property.1]
  · change (a : ℝ) = -1 at h
    linarith [a.property.1]
  · exact congrArg Sum.inr (Subtype.ext h)

local instance : MeasurableEq (Unit ⊕ Name) where
  measurableSet_diagonal := by
    have hm : Measurable realName := measurable_const.sumElim measurable_subtype_coe
    change MeasurableSet {x : (Unit ⊕ Name) × (Unit ⊕ Name) | x.1 = x.2}
    simpa only [Function.comp_apply, realName_injective.eq_iff] using
      measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)

def nameAt (q : PublicData d) (a : ℕ) : Unit ⊕ Name :=
  q.1 (slot d a).1 (slot d a).2

private theorem measurable_nameAt (a : ℕ) : Measurable (fun q : PublicData d ↦ nameAt q a) :=
  (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)

def present (q : PublicData d) (a : ℕ) : Prop := nameAt q a ≠ .inl ()

private theorem measurableSet_present (a : ℕ) :
    MeasurableSet {q : PublicData d | present q a} :=
  (measurableSet_eq_fun (measurable_nameAt a) measurable_const).compl

def directedMark (q : PublicData d) (a b : ℕ) := q.2.1 (slot d a) (slot d b)

private theorem measurable_directedMark (a b : ℕ) :
    Measurable (fun q : PublicData d ↦ directedMark q a b) :=
  (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))

/-- Both ends of a fixed tree edge are recorded when either end is marked. -/
def fixedStep (q : PublicData d) (a b : ℕ) : Prop :=
  present q a ∧ present q b ∧ (directedMark q a b = true ∨ directedMark q b a = true)

private theorem fixedStep_symm (q : PublicData d) {a b : ℕ} (h : fixedStep q a b) :
    fixedStep q b a := ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem measurableSet_fixedStep (a b : ℕ) :
    MeasurableSet {q : PublicData d | fixedStep q a b} :=
  (measurableSet_present a).inter ((measurableSet_present b).inter
    (((measurable_directedMark a b) (measurableSet_singleton true)).union
      ((measurable_directedMark b a) (measurableSet_singleton true))))

theorem reachable_some (q : PublicData d) (a : ℕ) :
    ∃ b, Relation.ReflTransGen (fixedStep q) a b := ⟨a, .refl⟩

def componentCode (q : PublicData d) (a : ℕ) : ℕ := Nat.find (reachable_some q a)

theorem measurable_componentCode (a : ℕ) : Measurable (fun q : PublicData d ↦ componentCode q a) :=
  measurable_find (fun q ↦ reachable_some q a)
    (fun b ↦ measurableSet_reachable fixedStep measurableSet_fixedStep a b)

private theorem reverse_reachable (q : PublicData d) {a b : ℕ}
    (h : Relation.ReflTransGen (fixedStep q) a b) : Relation.ReflTransGen (fixedStep q) b a := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.head (fixedStep_symm q h)

theorem componentCode_eq_iff (q : PublicData d) (a b : ℕ) :
    componentCode q a = componentCode q b ↔ Relation.ReflTransGen (fixedStep q) a b := by
  have hr (x : ℕ) : Relation.ReflTransGen (fixedStep q) x (componentCode q x) := Nat.find_spec _
  constructor
  · intro h
    have ha := hr a
    rw [h] at ha
    exact ha.trans (reverse_reachable q (hr b))
  · intro h
    exact le_antisymm (Nat.find_min' (reachable_some q a) (h.trans (hr b)))
      (Nat.find_min' (reachable_some q b) ((reverse_reachable q h).trans (hr a)))

def rootMatch (q : PublicData d) (a : ℕ) : Prop :=
  (slot d a).1 = 0 ∧ nameAt q a = .inr q.2.2.1

private theorem measurableSet_rootMatch (a : ℕ) : MeasurableSet {q : PublicData d | rootMatch q a} := by
  by_cases ha : (slot d a).1 = 0
  · simpa only [rootMatch, ha, true_and, Function.comp_apply] using
      measurableSet_eq_fun (measurable_nameAt (d := d) a)
        (measurable_inr.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · simp [rootMatch, ha]

def rootCandidate (q : PublicData d) (a : ℕ) : Prop :=
  rootMatch q a ∨ (¬ ∃ b, rootMatch q b) ∧ a = 0

theorem rootCandidate_exists (q : PublicData d) : ∃ a, rootCandidate q a := by
  by_cases h : ∃ b, rootMatch q b
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

def rootSlot (q : PublicData d) : ℕ := Nat.find (rootCandidate_exists q)

theorem rootSlot_matches {q : PublicData d} (h : ∃ b, rootMatch q b) : rootMatch q (rootSlot q) :=
  (Nat.find_spec (rootCandidate_exists q)).elim id (fun hx ↦ (hx.1 h).elim)

private theorem measurable_rootSlot : Measurable (rootSlot (d := d)) := by
  apply measurable_find rootCandidate_exists
  intro a
  have he : MeasurableSet {q : PublicData d | ∃ b, rootMatch q b} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion measurableSet_rootMatch
  have hn : MeasurableSet {q : PublicData d | ¬ ∃ b, rootMatch q b} := he.compl
  by_cases ha : a = 0
  · simpa only [rootCandidate, ha, and_true, Set.ofPred_or] using (measurableSet_rootMatch (d := d) 0).union hn
  · simpa only [rootCandidate, ha, and_false, or_false] using measurableSet_rootMatch (d := d) a

def rootCode (q : PublicData d) := componentCode q (rootSlot q)

theorem measurable_rootCode : Measurable (rootCode (d := d)) :=
  (measurable_from_prod_countable_left (f := fun p : PublicData d × ℕ ↦ componentCode p.1 p.2)
    measurable_componentCode).comp (measurable_id.prodMk measurable_rootSlot)

/-- One sorted slot pair per neighbouring pair of occupied slots. Distinct
slot pairs remain distinct labels even if they have the same component pair.
Unused labels and edges internal to a single component are harmless loops. -/
def endpoints (q : PublicData d) (e : ℕ) : ℕ × ℕ :=
  let (a,b) := Nat.unpair e
  if a < b ∧ (lattice d).Adj (slot d a).1 (slot d b).1 ∧ present q a ∧ present q b
    then (componentCode q a, componentCode q b)
    else (0,0)

theorem endpoints_pair {q : PublicData d} {a b : ℕ} (hab : a < b)
    (hadj : (lattice d).Adj (slot d a).1 (slot d b).1) (ha : present q a) (hb : present q b) :
    endpoints q (Nat.pair a b) = (componentCode q a, componentCode q b) := by
  simp [endpoints, hab, hadj, ha, hb]

theorem measurable_endpoints (e : ℕ) : Measurable (fun q : PublicData d ↦ endpoints q e) := by
  let a := (Nat.unpair e).1
  let b := (Nat.unpair e).2
  change Measurable (fun q : PublicData d ↦
    if a < b ∧ (lattice d).Adj (slot d a).1 (slot d b).1 ∧ present q a ∧ present q b
      then (componentCode q a, componentCode q b) else (0,0))
  by_cases hab : a < b <;> by_cases ha : (lattice d).Adj (slot d a).1 (slot d b).1
  all_goals simp only [hab, ha, true_and, false_and, ite_false]
  all_goals first | exact measurable_const |
    exact Measurable.ite ((measurableSet_present a).inter (measurableSet_present b))
      ((measurable_componentCode a).prodMk (measurable_componentCode b)) measurable_const

/-- Test on the public record for a locally finite candidate network with
an unbounded connected component containing the root. The incidence bound
counts parallel edge labels, and discards loops. -/
def step (q : PublicData d) (a b : ℕ) : Prop :=
  ∃ e : ℕ, endpoints q e = (a,b) ∨ endpoints q e = (b,a)

private theorem measurableSet_step (a b : ℕ) : MeasurableSet {q : PublicData d | step q a b} := by
  simp only [step, Set.ofPred_exists, Set.ofPred_or]
  exact MeasurableSet.iUnion fun e ↦
    (measurableSet_eq_fun (measurable_endpoints e) measurable_const).union
      (measurableSet_eq_fun (measurable_endpoints e) measurable_const)

def atVertex (q : PublicData d) (v e : ℕ) : Prop :=
  ((endpoints q e).1 = v ∨ (endpoints q e).2 = v) ∧ (endpoints q e).1 ≠ (endpoints q e).2

private theorem measurableSet_atVertex (v e : ℕ) :
    MeasurableSet {q : PublicData d | atVertex q v e} := by
  have hl := measurable_fst.comp (measurable_endpoints (d := d) e)
  have hr := measurable_snd.comp (measurable_endpoints (d := d) e)
  exact ((measurableSet_eq_fun hl measurable_const).union (measurableSet_eq_fun hr measurable_const)).inter
    (measurableSet_eq_fun hl hr).compl

def viable (q : PublicData d) : Prop :=
  (∀ k : ℕ, ∃ l : List ℕ, ValidPath (rootCode q) (step q) l ∧ k ≤ l.length) ∧
    ∀ v : ℕ, ∃ N : ℕ, ∀ e : ℕ, N ≤ e → ¬ atVertex q v e

theorem measurableSet_viable : MeasurableSet {q : PublicData d | viable q} := by
  simp only [viable, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun l ↦ ?_).inter
    (MeasurableSet.iInter fun v ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun e ↦ ?_)
  · exact (measurableSet_validPath rootCode step measurable_rootCode measurableSet_step l).inter (MeasurableSet.const _)
  · exact MeasurableSet.iInter fun _ ↦ (measurableSet_atVertex v e).compl

def completedRoot (q : PublicData d) : ℕ :=
  if viable q then rootCode q else 0

def completedEndpoints (q : PublicData d) (e : ℕ) : ℕ × ℕ :=
  if viable q then endpoints q e else (e,e+1)

theorem measurable_completedRoot : Measurable (completedRoot (d := d)) :=
  Measurable.ite measurableSet_viable measurable_rootCode measurable_const

theorem measurable_completedEndpoints (e : ℕ) :
    Measurable (fun q : PublicData d ↦ completedEndpoints q e) :=
  Measurable.ite measurableSet_viable (measurable_endpoints e) measurable_const

end PublicData

/-- A total ray-data witness for the numerical network used on exceptional
public records. Its successive cuts have exactly one crossing label. -/
def halfLine (Ω : Type*) : RecurrenceRayData Ω where
  root _ := 0
  tail _ e := e
  head _ e := e+1
  boundary _ A := (A ∪ A.image Nat.pred).filter fun e ↦
    (e ∈ A ∧ e+1 ∉ A) ∨ (e+1 ∈ A ∧ e ∉ A)
  mem_boundary := by
    intro z A e
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp ?_
    rintro (hl | hr)
    · exact Finset.mem_union_left _ hl.1
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e+1, hr.1, Nat.pred_succ e⟩)
  side _ n := Finset.range (n+1)
  rayEdge _ n := n
  rayVertex _ n := n
  ray_start _ := rfl
  ray_injective _ := Function.injective_id
  ray_endpoints _ _ := Or.inl ⟨rfl,rfl⟩
  ray_inside _ _ := Finset.self_mem_range_succ _
  ray_outside _ _ := Finset.notMem_range_self
  root_inside _ n := Finset.mem_range.mpr (Nat.zero_lt_succ n)

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)
    (D : RecurrenceRayData (MarkedSample d))

/-- On an almost-sure, publicly decidable (Borel) event, use the least
fixed-component slot and the sorted original pairs. The discarded records
use the infinite half-line, so a total ray and finite boundaries coexist
with the completed numerical formulas even there. -/
structure PublicNetworkCoding : Prop where
  viable_ae : ∀ᵐ z ∂markedLaw p d, PublicData.viable (observe z W)
  root : ∀ z, D.root z = PublicData.completedRoot (observe z W)
  ends : ∀ z e, (D.tail z e, D.head z e) = PublicData.completedEndpoints (observe z W) e

theorem PublicNetworkCoding.physical_ae (H : PublicNetworkCoding W D) :
    ∀ᵐ z ∂markedLaw p d, D.root z = PublicData.rootCode (observe z W) ∧
      ∀ e, (D.tail z e,D.head z e) = PublicData.endpoints (observe z W) e := by
  filter_upwards [H.viable_ae] with z hz
  exact ⟨(H.root z).trans (ite_eq_left hz), fun e ↦ (H.ends z e).trans (ite_eq_left hz)⟩

/-- Natural labels computed from the public record are measurable for the
observed σ-algebra independently of the unrevealed free tree. -/
theorem PublicNetworkCoding.observable (H : PublicNetworkCoding W D)
    (hs : ∀ n, Measurable[markedSpace d] (fun z ↦ D.side z n))
    (he : ∀ n, Measurable[markedSpace d] (fun z ↦ D.rayEdge z n)) :
    D.Observable (markedSpace d) (observedSpace W) := by
  have hq : Measurable[observedSpace W] (fun z ↦ observe z W) := comap_measurable _
  have hedge (e : ℕ) : Measurable[observedSpace W] (fun z ↦ (D.tail z e, D.head z e)) := by
    have h := (PublicData.measurable_completedEndpoints (d := d) e).comp hq
    exact (funext (fun z ↦ H.ends z e)) ▸ h
  refine ⟨?_, fun e ↦ measurable_fst.comp (hedge e), fun e ↦ measurable_snd.comp (hedge e), hs, he⟩
  exact (funext H.root) ▸ (PublicData.measurable_completedRoot.comp hq)

end BRW.Recurrence
