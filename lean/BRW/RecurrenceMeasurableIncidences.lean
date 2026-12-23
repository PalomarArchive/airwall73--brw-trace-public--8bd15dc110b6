module

public import BRW.RecurrenceMeasurableColonies

@[expose] public section

/-! To observe a fixed mark one may enumerate its entrance address, the
finite list of all incidence codes, and the directions in their sorted
order. On each such measurable event, coloring is a fixed Borel map of
two independent name coordinates. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical

namespace BRW.Recurrence
open Colonies

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

private abbrev Key := Option (List ℕ × List ℕ)

private def physicalKey (z : MarkedSample d) (w : List ℕ) : Key → Prop
  | none => sameClass p z w []
  | some (u,v) => sameClass p z w u ∧ v ∈ kestenTree z.1.1 ∧
      ((∃ j : ℕ, v = u ++ [j]) ∨ ∃ j : ℕ, u = v ++ [j]) ∧ ¬sameClass p z w v

private theorem key_iff {z : MarkedSample d} {w : List ℕ} (hw : w ∈ kestenTree z.1.1) (q : Key) :
    physicalKey p z w q ↔ ∃ i : Incidence 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) ⟨w,hw⟩),
      incidenceKey z.1 (marking p z) i = q := by
  cases q with
  | none =>
    constructor
    · rintro ⟨_, _, he⟩
      exact ⟨.formalRoot he.symm, rfl⟩
    · rintro ⟨i,hi⟩
      cases i with
      | edge => contradiction
      | formalRoot he => exact ⟨hw, (root z.1.1).property, he.symm⟩
  | some q =>
    obtain ⟨u,v⟩ := q
    constructor
    · rintro ⟨⟨_, hu, he⟩, hv, ha, hn⟩
      exact ⟨.edge ⟨u,hu⟩ ⟨v,hv⟩ ha he.symm (fun h => hn ⟨hw,hv,h.symm⟩), rfl⟩
    · rintro ⟨i, hi⟩
      cases i with
      | formalRoot => contradiction
      | edge x y ha he hn =>
        obtain rfl : u = x.val := (congrArg Prod.fst (Option.some.inj hi)).symm
        obtain rfl : v = y.val := (congrArg Prod.snd (Option.some.inj hi)).symm
        exact ⟨⟨hw,x.property,he.symm⟩,y.property,ha,fun ⟨_,_,h⟩ => hn h.symm⟩

private def physicalCode (z : MarkedSample d) (w : List ℕ) (k : ℕ) : Prop :=
  ∃ q : Key, Encodable.encode q = k ∧ physicalKey p z w q

private theorem measurableSet_physicalCode (w : List ℕ) (k : ℕ) :
    MeasurableSet {z : MarkedSample d | physicalCode p z w k} := by
  unfold physicalCode
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter (MeasurableSet.const _)
  cases q with
  | none => exact measurableSet_sameClass p w []
  | some q =>
    obtain ⟨u,v⟩ := q
    exact (measurableSet_sameClass p w u).inter
      (((measurable_fst.comp measurable_fst) (measurableSet_mem_kestenTree v)).inter
        ((MeasurableSet.const _).inter (measurableSet_sameClass p w v).compl))

private def keyDir (z : MarkedSample d) : Key → Dir d
  | none => (0,true)
  | some (u,v) => if v.dropLast = u ∧ v ≠ [] then z.1.2 v else ((z.1.2 u).1, !(z.1.2 u).2)

private def codeDir (z : MarkedSample d) (k : ℕ) : Dir d :=
  keyDir z ((Encodable.decode (α := Key) k).getD none)

private theorem measurable_codeDir (k : ℕ) : Measurable (fun z : MarkedSample d => codeDir z k) := by
  unfold codeDir
  generalize (Encodable.decode (α := Key) k).getD none = q
  cases q with
  | none => exact measurable_const
  | some q =>
    obtain ⟨u,v⟩ := q
    by_cases h : v.dropLast = u ∧ v ≠ []
    · simp only [keyDir, ite_eq_left h]
      exact (measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)
    · simp only [keyDir, ite_eq_right h]
      exact (measurable_of_countable (fun a : Dir d => (a.1,!a.2))).comp
        ((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst))

private theorem codeDir_eq {z : MarkedSample d} {C : Colony 0 z.1 (marking p z)}
    (i : Incidence 0 z.1 (marking p z) C) :
    codeDir z (Encodable.encode (incidenceKey z.1 (marking p z) i)) = i.direction 0 z.1 (marking p z) := by
  simp only [codeDir, Encodable.encodek, Option.getD_some]
  cases i <;> rfl

private def recordDir {n : ℕ} (g : Fin n → Dir d) (j : ℕ) : Dir d :=
  if hj : j < n then g ⟨j,hj⟩ else (0,true)

private def recordBit {p : CriticalOffspring} (W : BudWeights p d) (T : Finset ℕ)
    (g : Fin T.card → Dir d) (k : ℕ) (u : Name × Name) : Prop :=
  ∃ j : Fin T.card, ((T.orderIsoOfFin rfl) j).val = k ∧ j.val ∈
    (atomSampler (W.fixedSubsetLaw (Finset.range T.card) (recordDir g)).toMeasure
      (emptyChoice (Finset.range T.card)) u).val

private theorem measurableSet_recordBit {p : CriticalOffspring} (W : BudWeights p d)
    (T : Finset ℕ) (g : Fin T.card → Dir d) (k : ℕ) : MeasurableSet {u | recordBit W T g k u} := by
  unfold recordBit
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.inter (MeasurableSet.const _)
  exact (atomSampler_law (W.fixedSubsetLaw (Finset.range T.card) (recordDir g)).toMeasure
    (emptyChoice (Finset.range T.card))).measurable
      (Set.to_countable {J : (Finset.range T.card).powerset | j.val ∈ J.val}).measurableSet

private def recordMatches (z : MarkedSample d) (w : List ℕ) (T : Finset ℕ) (g : Fin T.card → Dir d) : Prop :=
  (∀ k, k ∈ T ↔ physicalCode p z w k) ∧ ∀ j, g j = codeDir z ((T.orderIsoOfFin rfl) j).val

private theorem measurableSet_recordMatches (w : List ℕ) (T : Finset ℕ) (g : Fin T.card → Dir d) :
    MeasurableSet {z | recordMatches p z w T g} := by
  unfold recordMatches
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    by_cases hk : k ∈ T
    · simpa [hk] using measurableSet_physicalCode (d := d) p w k
    · simp only [hk, false_iff]
      exact (measurableSet_physicalCode (d := d) p w k).compl
  · exact MeasurableSet.iInter fun j => measurableSet_eq_fun measurable_const (measurable_codeDir _)

private theorem physicalCode_iff {z : MarkedSample d} {w : List ℕ} (hw : w ∈ kestenTree z.1.1) (k : ℕ) :
    physicalCode p z w k ↔ ∃ i : Incidence 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) ⟨w,hw⟩),
      Encodable.encode (incidenceKey z.1 (marking p z) i) = k := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨i, rfl⟩ := (key_iff p hw q).mp h
    exact ⟨i,hq⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,hi,(key_iff p hw _).mpr ⟨i,rfl⟩⟩

private theorem bit_iff {p : CriticalOffspring} (W : BudWeights p d)
    (z : MarkedSample d) (C : Colony 0 z.1 (marking p z)) [Finite (Incidence 0 z.1 (marking p z) C)]
    (i : Incidence 0 z.1 (marking p z) C) :
    let T := incidenceCodes z.1 (marking p z) C
    let r := selectedAddress z.1 (marking p z) C
    let g (j : Fin T.card) := codeDir z ((T.orderIsoOfFin rfl) j).val
    i ∈ fixedAt W z C ↔ recordBit W T g (Encodable.encode (incidenceKey z.1 (marking p z) i))
      (z.2.2.1 r,z.2.2.2.1 r) := by
  dsimp only
  let T := incidenceCodes z.1 (marking p z) C
  let r := selectedAddress z.1 (marking p z) C
  let l := canonicalLabels z.1 (marking p z) C
  let key := keyEquiv z.1 (marking p z) C
  let g (j : Fin T.card) := codeDir z ((T.orderIsoOfFin rfl) j).val
  have hkey (j : Fin T.card) : Encodable.encode (incidenceKey z.1 (marking p z)
      (l.incidence ((rangeToFin T.card).symm j))) = ((T.orderIsoOfFin rfl) j).val := by
    change (key (key.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    change ((T.orderIsoOfFin rfl) ((rangeToFin T.card) ((rangeToFin T.card).symm j))).val = _
    rw [Equiv.apply_symm_apply]
  have hdir : l.direction = recordDir g := by
    funext n
    by_cases hn : n < T.card
    · let j : Fin T.card := ⟨n,hn⟩
      have h := (codeDir_eq p (l.incidence ((rangeToFin T.card).symm j))).symm
      rw [hkey] at h
      simpa [l, LabelledIncidences.direction, canonicalLabels, recordDir, g, hn, T, j, rangeToFin] using h
    · have hn' : n ∉ l.labels := fun h => hn (Finset.mem_range.mp h)
      simp [LabelledIncidences.direction, hn', recordDir, hn]
  let j := (rangeToFin T.card) (l.incidence.symm i)
  have hj : ((T.orderIsoOfFin rfl) j).val = Encodable.encode (incidenceKey z.1 (marking p z) i) := by
    have hcancel : (rangeToFin T.card).symm j = l.incidence.symm i := Equiv.symm_apply_apply _ _
    rw [← hkey j, hcancel, Equiv.apply_symm_apply]
  have hu (j' : Fin T.card) (h : ((T.orderIsoOfFin rfl) j').val = Encodable.encode
      (incidenceKey z.1 (marking p z) i)) : j' = j :=
    (T.orderIsoOfFin rfl).injective (Subtype.ext (h.trans hj.symm))
  unfold fixedAt
  simp only [dite_eq_left (inferInstance : Finite (Incidence 0 z.1 (marking p z) C))]
  change j.val ∈ (atomSampler (W.fixedSubsetLaw (Finset.range T.card) l.direction).toMeasure
    (emptyChoice (Finset.range T.card)) (z.2.2.1 r, z.2.2.2.1 r)).val ↔ _
  rw [hdir]
  exact ⟨fun h => ⟨j,hj,h⟩, fun ⟨j',h',hm⟩ => hu j' h' ▸ hm⟩

private def recordedFixed {p : CriticalOffspring} (W : BudWeights p d) (z : MarkedSample d) (w : List ℕ)
    (q : Key) : Prop :=
  ∃ (r : List ℕ) (T : Finset ℕ) (g : Fin T.card → Dir d),
    RepresentsAddress p z w r ∧ recordMatches p z w T g ∧
      recordBit W T g (Encodable.encode q) (z.2.2.1 r, z.2.2.2.1 r)

private theorem measurableSet_recordedFixed {p : CriticalOffspring} (W : BudWeights p d)
    (w : List ℕ) (q : Key) : MeasurableSet {z | recordedFixed W z w q} := by
  unfold recordedFixed
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun g => ?_
  refine (measurableSet_representsAddress p w r).inter ((measurableSet_recordMatches p w T g).inter ?_)
  have h₁ : Measurable (fun z : MarkedSample d => z.2.2.1 r) :=
    (measurable_pi_apply r).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have h₂ : Measurable (fun z : MarkedSample d => z.2.2.2.1 r) :=
    (measurable_pi_apply r).comp (((measurable_fst.comp measurable_snd).comp measurable_snd).comp measurable_snd)
  exact h₁.prodMk h₂ (measurableSet_recordBit W T g _)

private theorem recordedFixed_iff {p : CriticalOffspring} (W : BudWeights p d)
    (z : MarkedSample d) (w : List ℕ) (q : Key) :
    recordedFixed W z w q ↔ ∃ (hw : w ∈ kestenTree z.1.1)
      (i : Incidence 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) ⟨w,hw⟩)),
      incidenceKey z.1 (marking p z) i = q ∧ i ∈ fixedAt W z _ := by
  constructor
  · rintro ⟨r, T, g, ⟨hw,hr⟩, ⟨hT,hg⟩, hbit⟩
    let C := colonyOf 0 z.1 (marking p z) ⟨w,hw⟩
    have hm (i : Incidence 0 z.1 (marking p z) C) :
        Encodable.encode (incidenceKey z.1 (marking p z) i) ∈ T :=
      (hT _).mpr ((physicalCode_iff p hw _).mpr ⟨i,rfl⟩)
    let f (i : Incidence 0 z.1 (marking p z) C) : T := ⟨_, hm i⟩
    let _ : Finite (Incidence 0 z.1 (marking p z) C) := Finite.of_injective f (fun _ _ h =>
      incidenceKey_injective _ _ (Encodable.encode_injective (congrArg Subtype.val h)))
    have he : T = incidenceCodes z.1 (marking p z) C := by
      ext k
      exact (hT k).trans ((physicalCode_iff p hw k).trans (incidenceCodes_spec _ _ C k).symm)
    let P (X : Finset ℕ) := recordBit W X (fun j => codeDir z ((X.orderIsoOfFin rfl) j).val)
      (Encodable.encode q) (z.2.2.1 r,z.2.2.2.1 r)
    have hbit' : P T := by
      change recordBit W T _ _ _
      rw [← funext hg]
      exact hbit
    have hactual := (congrArg P he).mp hbit'
    obtain ⟨j, hj, _⟩ := (show P _ from hactual)
    have hmem := ((incidenceCodes z.1 (marking p z) C).orderIsoOfFin rfl j).property
    rw [hj] at hmem
    obtain ⟨i,hi⟩ := (incidenceCodes_spec _ _ C _).mp hmem
    have hi' := Encodable.encode_injective hi
    refine ⟨hw,i,hi',(bit_iff W z C i).mpr ?_⟩
    rw [hi, hr]
    exact hactual
  · rintro ⟨hw,i,rfl,hi⟩
    let C := colonyOf 0 z.1 (marking p z) ⟨w,hw⟩
    by_cases hf : Finite (Incidence 0 z.1 (marking p z) C)
    · let _ := hf
      refine ⟨_, incidenceCodes z.1 (marking p z) C, _, ⟨hw,rfl⟩, ⟨?_,fun _ => rfl⟩, (bit_iff W z C i).mp hi⟩
      intro k
      exact (incidenceCodes_spec _ _ C k).trans (physicalCode_iff p hw k).symm
    · simp [fixedAt, C, hf] at hi

variable {p} (W : BudWeights p d)

def DirectedFixed (z : MarkedSample d) (w v : List ℕ) : Prop :=
  ∃ e : ColonyTreeBond z.1 (marking p z), e.near.val = w ∧ e.far.val = v ∧ e.nearIncidence ∈ fixedAt W z _

def RootFixed (z : MarkedSample d) : Prop :=
  Incidence.formalRoot (rfl : colonyOf 0 z.1 (marking p z) (root z.1.1) = _) ∈ fixedAt W z _

theorem measurableSet_directedFixed (w v : List ℕ) : MeasurableSet {z | DirectedFixed W z w v} := by
  convert measurableSet_recordedFixed W w (some (w,v)) using 1
  ext z
  change DirectedFixed W z w v ↔ recordedFixed W z w _
  rw [recordedFixed_iff]
  constructor
  · rintro ⟨e,rfl,rfl,h⟩
    exact ⟨e.near.property,e.nearIncidence,rfl,h⟩
  · rintro ⟨hw,i,hi,h⟩
    cases i with
    | formalRoot => contradiction
    | edge x y ha he hn =>
      obtain rfl : w = x.val := (congrArg Prod.fst (Option.some.inj hi)).symm
      obtain rfl : v = y.val := (congrArg Prod.snd (Option.some.inj hi)).symm
      exact ⟨⟨x,y,ha,hn.symm⟩,rfl,rfl,h⟩

theorem measurableSet_rootFixed : MeasurableSet {z | RootFixed W z} := by
  convert measurableSet_recordedFixed W [] none using 1
  ext z
  change RootFixed W z ↔ recordedFixed W z [] none
  rw [recordedFixed_iff]
  constructor
  · intro h
    exact ⟨(root z.1.1).property,.formalRoot rfl,rfl,h⟩
  · rintro ⟨_,i,hi,h⟩
    cases i with
    | formalRoot => exact h
    | edge => contradiction

end BRW.Recurrence
