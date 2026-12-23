module

public import BRW.TransienceConditional
public import BRW.SpineEdgeOrientation
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! Proposition 3.10 of `critical_brw.tex`, lines 820–875. -/

noncomputable section

open Filter LatticeProb MeasureTheory
open scoped BigOperators Classical ENNReal Topology

namespace BRW.Cut

section GeneralDimension
variable [ambientStar : StarDimension]

def terminalCoordinates (t : NamedTerminal starDim) : Name × Name × Site starDim × Site starDim :=
  (t.name, t.carrier, t.site, t.toward)

local instance outsideTerminalMeasurable : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap terminalCoordinates inferInstance

local instance outsideTerminalInhabited : Inhabited (NamedTerminal starDim) :=
  ⟨⟨0, 0, 0, 0⟩⟩

local instance outsideNameInhabited : Inhabited Name := ⟨0⟩

local instance outsideProductMeasurableEq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] : MeasurableEq (α × β) where
  measurableSet_diagonal := by
    change MeasurableSet {p : (α × β) × (α × β) | p.1 = p.2}
    simp only [Prod.ext_iff, Set.ofPred_and]
    exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))

theorem measurable_terminalCoordinates : Measurable terminalCoordinates :=
  comap_measurable _

local instance outsideTerminalMeasurableEq : MeasurableEq (NamedTerminal starDim) where
  measurableSet_diagonal := by
    change MeasurableSet {p : NamedTerminal starDim × NamedTerminal starDim | p.1 = p.2}
    have hi : Function.Injective terminalCoordinates := by
      rintro ⟨a,b,x,y⟩ ⟨a',b',x',y'⟩ h
      simpa [terminalCoordinates] using h
    simpa only [Function.comp_apply, hi.eq_iff] using
      measurableSet_eq_fun (measurable_terminalCoordinates.comp measurable_fst)
        (measurable_terminalCoordinates.comp measurable_snd)

abbrev NamedStar := Name × Site starDim

def terminalStar (t : NamedTerminal starDim) : NamedStar := (t.carrier, t.site)

private theorem measurable_terminalStar : Measurable terminalStar :=
  ((measurable_fst.comp measurable_snd).comp measurable_terminalCoordinates).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_terminalCoordinates)

private theorem measurable_toward : Measurable (NamedTerminal.toward : NamedTerminal starDim → Site starDim) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_terminalCoordinates

def slotValue {α : Type*} [Inhabited α] : Unit ⊕ α → α :=
  Sum.elim (fun _ ↦ default) id

omit ambientStar in
private theorem measurable_slotValue {α : Type*} [Inhabited α] [MeasurableSpace α] :
    Measurable (slotValue : Unit ⊕ α → α) :=
  measurable_const.sumElim measurable_id

def listed {α : Type*} (a : Slots α) : Set α := {v | ∃ n, a n = .inr v}

private theorem measurableSet_slot_eq {X α : Type*} [MeasurableSpace X]
    [Inhabited α] [MeasurableSpace α] [MeasurableEq α] {f : X → Unit ⊕ α} {g : X → α}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | f z = .inr (g z)} := by
  have he : {z | f z = Sum.inr (g z)} =
      {z | f z ∈ Set.range Sum.inr} ∩ {z | slotValue (f z) = g z} := by
    ext z
    cases h : f z <;> simp [h, slotValue]
  rw [he]
  exact (hf measurableSet_range_inr).inter
    (measurableSet_eq_fun (measurable_slotValue.comp hf) hg)

private theorem measurableSet_listed {X α : Type*} [MeasurableSpace X]
    [Inhabited α] [MeasurableSpace α] [MeasurableEq α] {a : X → Slots α} {f : X → α}
    (ha : Measurable a) (hf : Measurable f) : MeasurableSet {z | f z ∈ listed (a z)} := by
  change MeasurableSet {z | ∃ n : ℕ, a z n = .inr (f z)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_slot_eq ((measurable_pi_apply n).comp ha) hf

def firstSlot {α : Type*} [Inhabited α] (a : Slots α) (n : ℕ) : Prop :=
  a n = .inr (slotValue (a n)) ∧ ∀ k < n, a k ≠ .inr (slotValue (a n))

private theorem measurableSet_firstSlot {X α : Type*} [MeasurableSpace X]
    [Inhabited α] [MeasurableSpace α] [MeasurableEq α] {a : X → Slots α}
    (ha : Measurable a) (n : ℕ) : MeasurableSet {z | firstSlot (a z) n} := by
  have hval := measurable_slotValue.comp ((measurable_pi_apply n).comp ha)
  unfold firstSlot
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_slot_eq ((measurable_pi_apply n).comp ha) hval).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ : k < n ↦
      (measurableSet_slot_eq ((measurable_pi_apply k).comp ha) hval).compl)

omit ambientStar in
private theorem tsum_listed {α : Type*} [Inhabited α] (a : Slots α) (P : α → Prop)
    (f : α → ℝ≥0∞) :
    (∑' v : {v ∈ listed a | P v}, f v.val) =
      ∑' n : ℕ, if firstSlot a n ∧ P (slotValue (a n)) then f (slotValue (a n)) else 0 := by
  let T := {n | firstSlot a n ∧ P (slotValue (a n))}
  let val : T → {v ∈ listed a | P v} :=
    fun n ↦ ⟨slotValue (a n), ⟨n, n.property.1.1⟩, n.property.2⟩
  have hinj : Function.Injective val := by
    intro n m h
    have he : slotValue (a n) = slotValue (a m) := congrArg Subtype.val h
    apply Subtype.ext
    rcases lt_trichotomy n.val m.val with hl | hl | hl
    · exact (m.property.1.2 n hl (n.property.1.1.trans (congrArg Sum.inr he))).elim
    · exact hl
    · exact (n.property.1.2 m hl (m.property.1.1.trans (congrArg Sum.inr he.symm))).elim
  have hsurj : Function.Surjective val := by
    intro v
    have he : ∃ n, a n = Sum.inr v.val := v.property.1
    let n := Nat.find he
    have hn : a n = .inr v.val := Nat.find_spec he
    have hv : slotValue (a n) = v.val := by rw [hn]; rfl
    refine ⟨⟨n, ⟨hn.trans (congrArg Sum.inr hv.symm), ?_⟩, hv.symm ▸ v.property.2⟩,
      Subtype.ext hv⟩
    intro k hk h
    exact Nat.find_min he hk (h.trans (congrArg Sum.inr hv))
  calc
    _ = ∑' n : T, f (slotValue (a n)) := ((Equiv.ofBijective val ⟨hinj, hsurj⟩).tsum_eq _).symm
    _ = _ := by
      simpa only [T, Set.indicator_apply, Set.mem_ofPred_eq] using
        (tsum_subtype T (fun n ↦ f (slotValue (a n))))

private theorem measurable_listedEncard {X α : Type*} [MeasurableSpace X]
    [Inhabited α] [MeasurableSpace α] [MeasurableEq α] {a : X → Slots α} (ha : Measurable a)
    {P : X → α → Prop} (hP : MeasurableSet {z : X × α | P z.1 z.2}) :
    Measurable (fun z ↦ (({v ∈ listed (a z) | P z v} : Set α).encard : ℝ≥0∞)) := by
  have he (z : X) := (ENNReal.tsum_set_one {v ∈ listed (a z) | P z v}).symm.trans
    (tsum_listed (a z) (P z) (fun _ ↦ 1))
  simp_rw [he]
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((measurableSet_firstSlot ha n).inter
    (hP.preimage (measurable_id.prodMk (measurable_slotValue.comp ((measurable_pi_apply n).comp ha)))))
    measurable_const measurable_const

omit ambientStar in
private theorem ncard_eq_floor {α : Type*} (A : Set α) :
    A.ncard = ⌊(A.encard : ℝ≥0∞).toReal⌋₊ := by
  rw [Set.ncard_def]
  exact ENat.recTopCoe (C := fun n ↦ n.toNat = ⌊(n : ℝ≥0∞).toReal⌋₊)
    (by simp) (fun n ↦ by simp) A.encard

private theorem measurable_conductance_code {X : Type*} [MeasurableSpace X]
    {a : X → Slots (NamedTerminal starDim)} {e : X → NamedEdge starDim}
    (ha : Measurable a) (he : Measurable e) :
    Measurable (fun z ↦ ((4 * ({v ∈ listed (a z) | v.bond = (e z).1.bond} :
      Set (NamedTerminal starDim)).ncard : ℕ) : ℝ≥0∞)) := by
  have h₁ := measurable_fst.comp he
  have hsite := measurable_snd.comp measurable_terminalStar
  have hb : MeasurableSet {z : X × NamedTerminal starDim | z.2.bond = (e z.1).1.bond} := by
    simp only [NamedTerminal.bond, Sym2.eq_iff, Set.ofPred_or, Set.ofPred_and]
    exact ((measurableSet_eq_fun (hsite.comp measurable_snd) (hsite.comp (h₁.comp measurable_fst))).inter
      (measurableSet_eq_fun (measurable_toward.comp measurable_snd)
        (measurable_toward.comp (h₁.comp measurable_fst)))).union
      ((measurableSet_eq_fun (hsite.comp measurable_snd) (measurable_toward.comp (h₁.comp measurable_fst))).inter
        (measurableSet_eq_fun (measurable_toward.comp measurable_snd) (hsite.comp (h₁.comp measurable_fst))))
  have hm := measurable_listedEncard ha (P := fun z v ↦ v.bond = (e z).1.bond) hb
  simp_rw [ncard_eq_floor]
  exact (measurable_of_countable (fun n : ℕ ↦ ((4 * n : ℕ) : ℝ≥0∞))).comp
    (Nat.measurable_floor.comp hm.ennreal_toReal)

def forwardCrosses (A : Set Name) (e : NamedEdge starDim) (b : Bool) : Prop :=
  (if b then e.1.carrier else e.2.carrier) ∈ A ∧ (if b then e.2.carrier else e.1.carrier) ∉ A

private theorem measurableSet_crosses {X : Type*} [MeasurableSpace X]
    {a : X → Slots Name} {e : X → NamedEdge starDim} (ha : Measurable a) (he : Measurable e)
    (b : Bool) : MeasurableSet {z | forwardCrosses (listed (a z)) (e z) b} := by
  have h₁ := measurableSet_listed ha
    (measurable_fst.comp (measurable_terminalStar.comp (measurable_fst.comp he)))
  have h₂ := measurableSet_listed ha
    (measurable_fst.comp (measurable_terminalStar.comp (measurable_snd.comp he)))
  cases b
  · exact h₂.inter h₁.compl
  · exact h₁.inter h₂.compl

private theorem measurable_cutConductance_code :
    Measurable (fun z : TestCode ↦ cutConductance (decodeTest z).observations (decodeTest z).rootSide) := by
  let pairs (z : TestCode) := z.2.2.2.1
  let terms (z : TestCode) := z.2.1
  let side (z : TestCode) := z.2.2.2.2.1
  have hp : Measurable pairs := by unfold pairs; fun_prop
  have ht : Measurable terms := by unfold terms; fun_prop
  have ha : Measurable side := by unfold side; fun_prop
  let P (z : TestCode) (e : NamedEdge starDim) :=
    forwardCrosses (listed (side z)) e true ∨ forwardCrosses (listed (side z)) e false
  let f (z : TestCode) (e : NamedEdge starDim) : ℝ≥0∞ :=
    ((4 * ({v ∈ listed (terms z) | v.bond = e.1.bond} : Set (NamedTerminal starDim)).ncard : ℕ) : ℝ≥0∞)
  have hsum (z : TestCode) :
      cutConductance (decodeTest z).observations (decodeTest z).rootSide =
        ∑' n : ℕ, if firstSlot (pairs z) n ∧ P z (slotValue (pairs z n))
          then f z (slotValue (pairs z n)) else 0 := by
    convert tsum_listed (pairs z) (P z) (f z) using 1
    all_goals
      apply tsum_congr
      intro n
      first | rfl | split_ifs <;> rfl
  simp_rw [hsum]
  apply Measurable.tsum
  intro n
  have he := measurable_slotValue.comp ((measurable_pi_apply n).comp hp)
  exact Measurable.ite ((measurableSet_firstSlot hp n).inter
    ((measurableSet_crosses ha he true).union (measurableSet_crosses ha he false)))
    (measurable_conductance_code ht he) measurable_const

end GeneralDimension

attribute [local instance] outsideTerminalMeasurable outsideTerminalInhabited
  outsideNameInhabited outsideTerminalMeasurableEq outsideProductMeasurableEq
local instance : MeasurableSpace (NamedTerminal 5) := @outsideTerminalMeasurable fiveStarDimension
local instance : Inhabited (NamedTerminal 5) := @outsideTerminalInhabited fiveStarDimension
local instance : MeasurableEq (NamedTerminal 5) := @outsideTerminalMeasurableEq fiveStarDimension

/-- The projected sites of stars on the root side and both sites of every
terminal carried there, as in line 828. A radius-zero test includes every cut. -/
def reaches (D : Observations 5) (A : Set Name) (s : ℝ) : Prop :=
  s ≤ 0 ∨ (∃ v ∈ D.stars, v.1 ∈ A ∧ s ≤ dist v.2 0) ∨
    ∃ t ∈ D.terminals, t.carrier ∈ A ∧ (s ≤ dist t.site 0 ∨ s ≤ dist t.toward 0)

private theorem measurableSet_reaches (s : ℝ) :
    MeasurableSet {z : TestCode | reaches (decodeTest z).observations (decodeTest z).rootSide s} := by
  let a (z : TestCode) := z.2.2.2.2.1
  have ha : Measurable a := by unfold a; fun_prop
  have hd : Measurable (fun x : Site 5 ↦ dist x 0) := measurable_of_countable _
  have ms (n : ℕ) : Measurable (fun z : TestCode ↦ z.1 n) := by fun_prop
  have mt (n : ℕ) : Measurable (fun z : TestCode ↦ z.2.1 n) := by fun_prop
  have eq : {z : TestCode | reaches (decodeTest z).observations (decodeTest z).rootSide s} =
      {z | s ≤ 0} ∪ (⋃ n : ℕ, {z | z.1 n = .inr (slotValue (z.1 n)) ∧
        (slotValue (z.1 n)).1 ∈ listed (a z) ∧ s ≤ dist (slotValue (z.1 n)).2 0}) ∪
      (⋃ n : ℕ, {z | z.2.1 n = .inr (slotValue (z.2.1 n)) ∧
        (slotValue (z.2.1 n)).carrier ∈ listed (a z) ∧
          (s ≤ dist (slotValue (z.2.1 n)).site 0 ∨ s ≤ dist (slotValue (z.2.1 n)).toward 0)}) := by
    ext z
    have exists_slot {α : Type} [Inhabited α] (b : Slots α) (P : α → Prop) :
        (∃ v ∈ listed b, P v) ↔ ∃ n, b n = .inr (slotValue (b n)) ∧ P (slotValue (b n)) := by
      constructor
      · rintro ⟨v, ⟨n, hn⟩, hv⟩
        refine ⟨n, ?_⟩
        rw [hn]
        exact ⟨rfl, hv⟩
      · rintro ⟨n, hn, hv⟩
        exact ⟨_, ⟨n, hn⟩, hv⟩
    change (s ≤ 0 ∨ (∃ v ∈ listed z.1, v.1 ∈ listed (a z) ∧ s ≤ dist v.2 0) ∨
      (∃ t ∈ listed z.2.1, t.carrier ∈ listed (a z) ∧
        (s ≤ dist t.site 0 ∨ s ≤ dist t.toward 0))) ↔ _
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [exists_slot z.1 (fun v ↦ v.1 ∈ listed (a z) ∧ s ≤ dist v.2 0),
      exists_slot z.2.1 (fun t ↦ t.carrier ∈ listed (a z) ∧
        (s ≤ dist t.site 0 ∨ s ≤ dist t.toward 0))]
    exact or_assoc.symm
  rw [eq]
  apply (MeasurableSet.union (MeasurableSet.union (MeasurableSet.const _) ?_) ?_)
  · apply MeasurableSet.iUnion
    intro n
    have hv := measurable_slotValue.comp (ms n)
    exact (measurableSet_slot_eq (ms n) hv).inter
      ((measurableSet_listed ha (measurable_fst.comp hv)).inter
        (measurableSet_le measurable_const (hd.comp (measurable_snd.comp hv))))
  · apply MeasurableSet.iUnion
    intro n
    have hv := measurable_slotValue.comp (mt n)
    have hv' := measurable_terminalStar.comp hv
    exact (measurableSet_slot_eq (mt n) hv).inter
      ((measurableSet_listed ha (measurable_fst.comp hv')).inter
        ((measurableSet_le measurable_const (hd.comp (measurable_snd.comp hv'))).union
          (measurableSet_le measurable_const (hd.comp (measurable_toward.comp hv)))))

def farInverse (s : ℝ) (t : TestInput) : ℝ≥0∞ :=
  if reaches t.observations t.rootSide s then inverseBoundary t else 0

private theorem measurable_farInverse (s : ℝ) : measurableTest (farInverse s) :=
  Measurable.ite (measurableSet_reaches s) measurable_cutConductance_code.inv measurable_const

/-- The maximal site norm of the ordinary tree, allowing infinity. -/
def ordinaryRadius (t : OrdinarySample) : ℝ≥0∞ :=
  ⨆ w : List ℕ, if w ∈ ordinaryTree t.1 then ENNReal.ofReal (dist (position 0 t.2 w) 0) else 0

private theorem measurable_ordinaryRadius : Measurable ordinaryRadius := by
  unfold ordinaryRadius
  apply Measurable.iSup
  intro w
  apply Measurable.ite _ ((measurable_of_countable (fun x : Site 5 ↦
    ENNReal.ofReal (dist x 0))).comp ((measurable_position 0 w).comp measurable_snd)) measurable_const
  change MeasurableSet {t : OrdinarySample | ∀ i : Fin w.length, w[i] < t.1 (w.take i)}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    ((measurable_pi_apply (w.take i)).comp measurable_fst)

private theorem ofReal_dist_le_ordinaryRadius {t : OrdinarySample} {w : List ℕ}
    (hw : w ∈ ordinaryTree t.1) :
    ENNReal.ofReal (dist (position 0 t.2 w) 0) ≤ ordinaryRadius t := by
  have h := le_iSup (fun v : List ℕ ↦
    if v ∈ ordinaryTree t.1 then ENNReal.ofReal (dist (position 0 t.2 v) 0) else 0) w
  simpa only [ite_eq_left hw, ordinaryRadius] using h

/-- The ordinary spatial radius tail cited at lines 598 and 601, with
`1 + r` in the denominator after absorbing the bounded range into the constant. -/
def OrdinaryRadiusTail (p : CriticalOffspring) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 ≤ r →
    ordinarySpatialLaw p {t | ENNReal.ofReal r ≤ ordinaryRadius t} ≤
      ENNReal.ofReal (A / (1 + r)^2)

/-- The hit event in lines 599 and 834, expressed using the maximum norm. -/
def hitsCube (u : SpatialTree 5) (r : ℝ≥0∞) : Prop :=
  ∃ a ∈ u.vertices, ENNReal.ofReal (dist (u.site a) 0) ≤ r

/-- The Zhu capacity bound cited at lines 599 and 602–603. Monotonicity
absorbs radii below one into the constant. The bound at infinity is automatic. -/
def CubeHitMassBound {U : Type*} [MeasurableSpace U] (ν : Measure U)
    (view : U → SpatialTree 5) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ≥0∞,
    ν {u | hitsCube (view u) r} ≤ ENNReal.ofReal B * (1 + r)

private theorem ordinary_incidence_sites_le (G : Forest) {p : Incidence}
    (hp : G.adjacent p.1 p.2) (h : ∃ w, p.1 = .inl w) :
    ENNReal.ofReal (dist (G.site p.1) 0) ≤ ordinaryRadius G.ordinary ∧
    ENNReal.ofReal (dist (G.site p.2) 0) ≤ ordinaryRadius G.ordinary := by
  rcases p with ⟨v, u⟩
  obtain ⟨w, rfl⟩ := h
  cases u with
  | inr a => exact hp.elim
  | inl v =>
    rcases hp with ⟨he, h⟩ | ⟨he, h⟩
    · exact ⟨ofReal_dist_le_ordinaryRadius (h ▸ he.2.2), ofReal_dist_le_ordinaryRadius he.2.1⟩
    · exact ⟨ofReal_dist_le_ordinaryRadius he.2.1, ofReal_dist_le_ordinaryRadius (h ▸ he.2.2)⟩

private theorem ordinary_of_mem_side (G : Forest) {f : ForestNames} (hf : Function.Injective f)
    {v : Vertex} (h : f (.inl v) ∈ G.ordinarySide f) :
    ∃ w, v = .inl w ∧ w ∈ ordinaryTree G.ordinary.1 := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, (Sum.inl.inj (hf he)).symm, hw.1⟩

private theorem forest_reaches_le_radius (G : Forest) {f : ForestNames} (hf : Function.Injective f)
    (M : G.Draw) {s : ℝ} (hs : reaches (G.observe f M) (G.ordinarySide f) s) :
    ENNReal.ofReal s ≤ ordinaryRadius G.ordinary := by
  rcases hs with hs | hs | hs
  · simp [ENNReal.ofReal_eq_zero.mpr hs]
  · obtain ⟨_, ⟨v, _, rfl⟩, hv, hdist⟩ := hs
    obtain ⟨w, rfl, hw⟩ := ordinary_of_mem_side G hf hv
    exact (ENNReal.ofReal_le_ofReal hdist).trans (ofReal_dist_le_ordinaryRadius hw)
  · obtain ⟨_, ⟨p, hp, rfl⟩, hc, hdist⟩ := hs
    obtain ⟨w, hw, _⟩ := ordinary_of_mem_side G hf hc
    have hsites := ordinary_incidence_sites_le G hp.2 ⟨w, hw⟩
    exact hdist.elim (fun h ↦ (ENNReal.ofReal_le_ofReal h).trans hsites.1)
      (fun h ↦ (ENNReal.ofReal_le_ofReal h).trans hsites.2)

private theorem forest_separated_hits (G : Forest) {f : ForestNames} (hf : Function.Injective f)
    {b : Five.Bond} {p q : Incidence} (hp : p ∈ G.terminalFiber b) (hq : q ∈ G.terminalFiber b)
    (hpA : (G.record f p).carrier ∈ G.ordinarySide f)
    (hqA : (G.record f q).carrier ∉ G.ordinarySide f) :
    hitsCube G.eternal (ordinaryRadius G.ordinary) := by
  obtain ⟨w, hw, _⟩ := ordinary_of_mem_side G hf hpA
  have hr := ordinary_incidence_sites_le G hp.1.2 ⟨w, hw⟩
  have hbond : s(G.site p.1, G.site p.2) = s(G.site q.1, G.site q.2) := hp.2.trans hq.2.symm
  have hdist : ENNReal.ofReal (dist (G.site q.1) 0) ≤ ordinaryRadius G.ordinary := by
    rcases Sym2.eq_iff.mp hbond with h | h
    · exact h.1 ▸ hr.1
    · exact h.2 ▸ hr.2
  rcases q with ⟨v, u⟩
  cases v with
  | inl v => exact (hqA ⟨v, hq.1.1, rfl⟩).elim
  | inr v => exact ⟨v, hq.1.1.1, hdist⟩

private theorem forest_crossing_hits (G : Forest) {f : ForestNames} (hf : Function.Injective f)
    (M : G.Draw) {e : NamedEdge 5} (he : e ∈ crossing (G.observe f M) (G.ordinarySide f)) :
    hitsCube G.eternal (ordinaryRadius G.ordinary) := by
  obtain ⟨⟨b, q, _, rfl⟩, h | h⟩ := he
  · exact forest_separated_hits G hf q.1.property.2.1 q.2.property.2.1 h.1 h.2
  · exact forest_separated_hits G hf q.2.property.2.1 q.1.property.2.1 h.1 h.2

private theorem boundary_mul_inverse_le_one (r : ℝ≥0∞) : r * r⁻¹ ≤ 1 := by
  by_cases hz : r = 0
  · simp [hz]
  by_cases ht : r = ⊤
  · simp [ht]
  exact (ENNReal.mul_inv_cancel hz ht).le

/-- The forest sum is bounded by the indicator that the cut reaches the
threshold and the eternal tree hits the ordinary tree's cube. -/
private theorem forestValue_farInverse_le (s : ℝ) (t : OrdinarySample) (u : SpatialTree 5) :
    forestValue (farInverse s) t u ≤
      (if ENNReal.ofReal s ≤ ordinaryRadius t ∧ hitsCube u (ordinaryRadius t) then 1 else 0) := by
  let G : Forest := ⟨t, u⟩
  let B : ℝ≥0∞ :=
    if ENNReal.ofReal s ≤ ordinaryRadius t ∧ hitsCube u (ordinaryRadius t) then 1 else 0
  change (∫⁻ z : ForestNames × G.Draw, _ ∂G.randomization) ≤ B
  rw [← show (∫⁻ _z : ForestNames × G.Draw, B ∂G.randomization) = B by simp]
  apply lintegral_mono_ae
  filter_upwards [G.randomization_good] with z hz
  let D := G.observe z.1 z.2
  let A := G.ordinarySide z.1
  change (∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞) * farInverse s ⟨D, A, e.val⟩) ≤ B
  by_cases hhit : ENNReal.ofReal s ≤ ordinaryRadius t ∧ hitsCube u (ordinaryRadius t)
  · rw [show B = 1 by simp [B, hhit]]
    calc
      _ ≤ ∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞) * (cutConductance D A)⁻¹ := by
        apply ENNReal.tsum_le_tsum
        intro e
        gcongr
        by_cases hr : reaches D A s <;> simp [farInverse, inverseBoundary, hr]
      _ = cutConductance D A * (cutConductance D A)⁻¹ := ENNReal.tsum_mul_right
      _ ≤ 1 := boundary_mul_inverse_le_one _
  · have hzero (e : crossing D A) : farInverse s ⟨D, A, e.val⟩ = 0 := by
      have hn : ¬ reaches D A s := fun hr ↦ hhit
        ⟨forest_reaches_le_radius G hz.1 z.2 hr, forest_crossing_hits G hz.1 z.2 e.property⟩
      simp [farInverse, hn]
    simp [hzero]

def radiusMoment (s : ℝ) (t : OrdinarySample) : ℝ≥0∞ :=
  if ENNReal.ofReal s ≤ ordinaryRadius t then 1 + ordinaryRadius t else 0

private theorem measurable_radiusMoment (s : ℝ) : Measurable (radiusMoment s) :=
  Measurable.ite (measurableSet_le measurable_const measurable_ordinaryRadius)
    (measurable_const.add measurable_ordinaryRadius) measurable_const

private theorem lintegral_forestValue_farInverse_le {U : Type*} [MeasurableSpace U]
    {ν : Measure U} {view : U → SpatialTree 5} {B : ℝ}
    (hB : ∀ r : ℝ≥0∞, ν {u | hitsCube (view u) r} ≤ ENNReal.ofReal B * (1 + r))
    (s : ℝ) (t : OrdinarySample) :
    (∫⁻ u, forestValue (farInverse s) t (view u) ∂ν) ≤ ENNReal.ofReal B * radiusMoment s t := by
  apply le_trans (lintegral_mono (fun u ↦ forestValue_farInverse_le s t (view u)))
  by_cases hs : ENNReal.ofReal s ≤ ordinaryRadius t
  · simp only [hs, true_and, radiusMoment, ite_true]
    exact (lintegral_indicator_one_le (μ := ν) {u | hitsCube (view u) (ordinaryRadius t)}).trans
      (hB (ordinaryRadius t))
  · simp [radiusMoment, hs]

/-- Integrating the quadratic radius tail on dyadic intervals gives the
truncated first moment in lines 838–840. -/
private theorem lintegral_radiusMoment_le {p : CriticalOffspring} {A s : ℝ}
    (hA : 0 < A) (htail : ∀ r : ℝ, 0 ≤ r →
      ordinarySpatialLaw p {t | ENNReal.ofReal r ≤ ordinaryRadius t} ≤
        ENNReal.ofReal (A / (1 + r)^2))
    (hs : 0 ≤ s) :
    (∫⁻ t, radiusMoment s t ∂ordinarySpatialLaw p) ≤ ENNReal.ofReal (4 * A / (1 + s)) := by
  let base := 1 + s
  let scale (n : ℕ) := base * (2 : ℝ)^n
  let event (n : ℕ) : Set OrdinarySample := {t | ENNReal.ofReal (scale n - 1) ≤ ordinaryRadius t}
  let layer (n : ℕ) := (event n).indicator (fun _ ↦ ENNReal.ofReal (scale (n+1)))
  have hb : 0 < base := by dsimp [base]; positivity
  have hone (n : ℕ) : 1 ≤ scale n := by
    exact one_le_mul_of_one_le_of_one_le (by dsimp [base]; linarith) (one_le_pow₀ (by norm_num))
  have hevent (n : ℕ) (t : OrdinarySample) :
      t ∈ event n ↔ ENNReal.ofReal (scale n) ≤ 1 + ordinaryRadius t := by
    rw [show scale n = 1 + (scale n - 1) by ring, ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (hone n)), ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).symm
  have hm (n : ℕ) : MeasurableSet (event n) :=
    measurableSet_le measurable_const measurable_ordinaryRadius
  have hcover (t : OrdinarySample) : radiusMoment s t ≤ ∑' n, layer n t := by
    by_cases h : ENNReal.ofReal s ≤ ordinaryRadius t
    · rw [radiusMoment, ite_eq_left h]
      let y := 1 + ordinaryRadius t
      have hy : ENNReal.ofReal base ≤ y := by
        have h₀ : t ∈ event 0 := by simpa [event, scale, base] using h
        simpa only [scale, pow_zero, mul_one, y] using (hevent 0 t).mp h₀
      by_cases hyTop : y = ⊤
      · change y ≤ _
        rw [hyTop, top_le_iff]
        by_contra! hf
        let S := ∑' n, layer n t
        have hS : S ≠ ⊤ := hf
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (S.toReal / base) (by norm_num : (1 : ℝ) < 2)
        have hn' : S.toReal < scale (n + 1) := by
          have hlt := (div_lt_iff₀ hb).mp hn
          calc
            _ < scale n := by simpa [scale, mul_comm] using hlt
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)) hb.le
        have ht : t ∈ event n := (hevent n t).mpr (by change _ ≤ y; rw [hyTop]; exact le_top)
        have hle : ENNReal.ofReal (scale (n+1)) ≤ S := by
          simpa only [layer, Set.indicator_of_mem ht] using (ENNReal.le_tsum (f := fun n ↦ layer n t) n)
        exact (not_lt_of_ge ((ENNReal.ofReal_le_iff_le_toReal hS).mp hle)) hn'
      · have hratio : 1 ≤ y.toReal / base := by
          apply (le_div_iff₀ hb).2
          simpa only [one_mul] using (ENNReal.ofReal_le_iff_le_toReal hyTop).mp hy
        obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
        have hlow : scale n ≤ y.toReal := by simpa only [scale, mul_comm base] using (le_div_iff₀ hb).mp hlo
        have hhigh : y.toReal ≤ scale (n+1) := by
          simpa only [scale, mul_comm base] using ((div_lt_iff₀ hb).mp hhi).le
        have ht : t ∈ event n := (hevent n t).mpr ((ENNReal.ofReal_le_iff_le_toReal hyTop).mpr hlow)
        calc
          y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hyTop).symm
          _ ≤ ENNReal.ofReal (scale (n+1)) := ENNReal.ofReal_le_ofReal hhigh
          _ = layer n t := (Set.indicator_of_mem ht (fun _ ↦ ENNReal.ofReal (scale (n+1)))).symm
          _ ≤ _ := ENNReal.le_tsum (f := fun n ↦ layer n t) n
    · simp [radiusMoment, h]
  calc
    _ ≤ ∑' n, ∫⁻ t, layer n t ∂ordinarySpatialLaw p := by
      rw [← lintegral_tsum (fun n ↦ (measurable_const.indicator (hm n)).aemeasurable)]
      exact lintegral_mono hcover
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * A / base) * (2⁻¹ : ℝ≥0∞)^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      dsimp only [layer]
      rw [lintegral_indicator_const (hm n)]
      have htail' := htail (scale n - 1) (sub_nonneg.mpr (hone n))
      rw [show 1 + (scale n - 1) = scale n by ring] at htail'
      refine (mul_le_mul_of_nonneg_left htail' bot_le).trans_eq ?_
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
        simp [div_eq_mul_inv]
      rw [← ENNReal.ofReal_mul (zero_le_one.trans (hone (n+1))), hhalf,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 2 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A / base)]
      congr 1
      simp only [scale, pow_succ _ n, div_pow, one_pow]
      field_simp
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A / base)]
      congr 1
      ring

private theorem lintegral_conditionalFarInverse_le {U : Type*} [MeasurableSpace U]
    {p : CriticalOffspring} {ν : Measure U} {view : U → SpatialTree 5}
    {Q : Measure (Observations 5)} {K : Five.CutIntensity}
    (hCut : CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : PalmNormalized p ν view) (hDis : RepresentsCutIntensity p Q K)
    (hRadius : OrdinaryRadiusTail p) (hHit : CubeHitMassBound ν view) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, conditionalCutMean K (farInverse s) D ∂Q) ≤ ENNReal.ofReal (C / (1 + s)) := by
  obtain ⟨A, hA, htail⟩ := hRadius
  obtain ⟨B, hB, hmass⟩ := hHit
  let a : ℝ≥0∞ := (2 * 5) / (p.μ 0)^2
  have ha : a ≠ ⊤ := (ENNReal.div_lt_top (by norm_num)
    (pow_ne_zero _ (leaf_probability_pos p).ne')).ne
  refine ⟨a.toReal * (B * (4 * A)) + 1, by positivity, fun s hs ↦ ?_⟩
  have hh := hDis.setIntegral (farInverse s) (measurable_farInverse s) Set.univ MeasurableSet.univ
  have hon : onObservation Set.univ (farInverse s) = farInverse s := by
    funext t
    simp [onObservation]
  rw [Measure.restrict_univ, hon, hCut hView hPalm _ (measurable_farInverse s)] at hh
  erw [hh]
  change a * _ ≤ _
  calc
    _ ≤ a * (∫⁻ t, ENNReal.ofReal B * radiusMoment s t ∂ordinarySpatialLaw p) :=
      mul_le_mul_of_nonneg_left (lintegral_mono (lintegral_forestValue_farInverse_le hmass s)) bot_le
    _ ≤ a * (ENNReal.ofReal B * ENNReal.ofReal (4 * A / (1 + s))) := by
      rw [lintegral_const_mul _ (measurable_radiusMoment s)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (lintegral_radiusMoment_le hA htail hs) bot_le) bot_le
    _ = ENNReal.ofReal (a.toReal * (B * (4 * A)) / (1 + s)) := by
      calc
        _ = ENNReal.ofReal a.toReal * (ENNReal.ofReal B * ENNReal.ofReal (4 * A / (1 + s))) := by
          rw [ENNReal.ofReal_toReal ha]
        _ = _ := by
          rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1
          ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

private theorem potential_le_farInverse (K : Five.CutIntensity) (D : Observations 5)
    (v : NamedStar) (hv : v ∈ D.stars) {s : ℝ} (hs : s ≤ dist v.2 0) :
    crossingPotential K D v.1 ≤ conditionalCutMean K (farInverse s) D := by
  apply lintegral_mono
  intro m
  change (if v.1 ∈ m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0) ≤ _
  by_cases h : v.1 ∈ m.rootSide
  · have hr : reaches D m.rootSide s := Or.inr (Or.inl ⟨v, hv, h, hs⟩)
    simp [h, farInverse, inverseBoundary, hr]
  · simp [h]

private theorem potential_le_farInverse_zero (K : Five.CutIntensity) (D : Observations 5) (u : Name) :
    crossingPotential K D u ≤ conditionalCutMean K (farInverse 0) D := by
  apply lintegral_mono
  intro m
  change (if u ∈ m.rootSide then (cutConductance D m.rootSide)⁻¹ else 0) ≤ _
  by_cases h : u ∈ m.rootSide <;> simp [h, farInverse, inverseBoundary, reaches]

def starsAt (D : Observations 5) (x : Site 5) := {v ∈ D.stars | v.2 = x}

def pairsAt (D : Observations 5) (x : Site 5) :=
  {e ∈ D.pairs | e.1.site = x ∨ e.2.site = x}

structure ExteriorGeometry (D : Observations 5) : Prop where
  starsFinite : ∀ x, (starsAt D x).Finite
  pairsFinite : ∀ x, (pairsAt D x).Finite
  endpoints : ∀ e ∈ D.pairs,
    terminalStar e.1 ∈ D.stars ∧ terminalStar e.2 ∈ D.stars ∧ e.1.toward = e.2.site

private theorem measurableSet_allListed {X α : Type*} [MeasurableSpace X]
    [Inhabited α] [MeasurableSpace α] [MeasurableEq α] {a : X → Slots α}
    (ha : Measurable a) {P : X → α → Prop} (hP : MeasurableSet {z : X × α | P z.1 z.2}) :
    MeasurableSet {z | ∀ v ∈ listed (a z), P z v} := by
  have eq : {z | ∀ v ∈ listed (a z), P z v} =
      ⋂ n : ℕ, {z | a z n = .inr (slotValue (a z n)) → P z (slotValue (a z n))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · exact fun h n hn ↦ h _ ⟨n, hn⟩
    · rintro h v ⟨n, hn⟩
      have hh := h n
      rw [hn] at hh
      exact hh rfl
  rw [eq]
  apply MeasurableSet.iInter
  intro n
  have hn := (measurable_pi_apply n).comp ha
  have hv := measurable_slotValue.comp hn
  have h := (measurableSet_slot_eq hn hv).compl.union (hP.preimage (measurable_id.prodMk hv))
  convert h using 1
  ext z
  change (a z n = .inr (slotValue (a z n)) → P z (slotValue (a z n))) ↔
    (a z n ≠ .inr (slotValue (a z n)) ∨ P z (slotValue (a z n)))
  tauto

private theorem measurableSet_exteriorGeometry : MeasurableSet {D | ExteriorGeometry D} := by
  change MeasurableSet {z : TestCode | ExteriorGeometry (decodeTest z).observations}
  let a (z : TestCode) := z.1
  let b (z : TestCode) := z.2.2.2.1
  have ha : Measurable a := measurable_fst
  have hb : Measurable b := by unfold b; fun_prop
  have hs (x : Site 5) : MeasurableSet {z : TestCode |
      (starsAt (decodeTest z).observations x).Finite} := by
    have hm := measurable_listedEncard ha (P := fun _ (v : NamedStar) ↦ v.2 = x)
    have hm' : Measurable (fun z : TestCode ↦
        ((starsAt (decodeTest z).observations x).encard : ℝ≥0∞)) :=
      hm (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
    simpa only [ENat.toENNReal_lt_top, Set.encard_lt_top_iff] using
      measurableSet_lt hm' (measurable_const (a := ⊤))
  have hsite := measurable_snd.comp measurable_terminalStar
  have hp (x : Site 5) : MeasurableSet {z : TestCode |
      (pairsAt (decodeTest z).observations x).Finite} := by
    have hm' : Measurable (fun z : TestCode ↦
        ((pairsAt (decodeTest z).observations x).encard : ℝ≥0∞)) :=
      measurable_listedEncard hb (P := fun _ e ↦ e.1.site = x ∨ e.2.site = x)
        ((measurableSet_eq_fun (hsite.comp (measurable_fst.comp measurable_snd)) measurable_const).union
          (measurableSet_eq_fun (hsite.comp (measurable_snd.comp measurable_snd)) measurable_const))
    simpa only [ENat.toENNReal_lt_top, Set.encard_lt_top_iff] using
      measurableSet_lt hm' (measurable_const (a := ⊤))
  have he : MeasurableSet {z : TestCode | ∀ e ∈ (decodeTest z).observations.pairs,
      terminalStar e.1 ∈ (decodeTest z).observations.stars ∧
        terminalStar e.2 ∈ (decodeTest z).observations.stars ∧ e.1.toward = e.2.site} :=
    measurableSet_allListed hb (P := fun z e ↦
      terminalStar e.1 ∈ listed (a z) ∧ terminalStar e.2 ∈ listed (a z) ∧ e.1.toward = e.2.site)
      ((measurableSet_listed (ha.comp measurable_fst)
        (measurable_terminalStar.comp (measurable_fst.comp measurable_snd))).inter
        ((measurableSet_listed (ha.comp measurable_fst)
          (measurable_terminalStar.comp (measurable_snd.comp measurable_snd))).inter
          (measurableSet_eq_fun (measurable_toward.comp (measurable_fst.comp measurable_snd))
            (hsite.comp (measurable_snd.comp measurable_snd)))))
  have hall (z : TestCode) : ExteriorGeometry (decodeTest z).observations ↔
      (∀ x, (starsAt (decodeTest z).observations x).Finite) ∧
      (∀ x, (pairsAt (decodeTest z).observations x).Finite) ∧
      (∀ e ∈ (decodeTest z).observations.pairs, terminalStar e.1 ∈ (decodeTest z).observations.stars ∧
        terminalStar e.2 ∈ (decodeTest z).observations.stars ∧ e.1.toward = e.2.site) :=
    ⟨fun h ↦ ⟨h.starsFinite, h.pairsFinite, h.endpoints⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [hall, Set.ofPred_and]
  exact ((by simpa only [Set.ofPred_forall] using MeasurableSet.iInter hs) :
    MeasurableSet {z | ∀ x, (starsAt (decodeTest z).observations x).Finite}).inter
      (((by simpa only [Set.ofPred_forall] using MeasurableSet.iInter hp) :
        MeasurableSet {z | ∀ x, (pairsAt (decodeTest z).observations x).Finite}).inter he)

private theorem exteriorGeometry_observed (ω : SpatialSample 5) (z : Five.Draw ω)
    (hf : ∀ x : Site 5, {w : List ℕ | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = x}.Finite) :
    ExteriorGeometry (Five.observed ω z) := by
  let D := Five.observed ω z
  have hs (x : Site 5) : (starsAt D x).Finite := by
    have hpre := (hf x).preimage (f := fun v : Star (Five.TreeSet ω) ↦ v.val) Subtype.val_injective.injOn
    apply (hpre.image (fun v : Star (Five.TreeSet ω) ↦ (z.1 (.inl v), position 0 ω.2 v.val))).subset
    rintro _ ⟨⟨v, rfl⟩, hx⟩
    exact ⟨v, ⟨v.property.1, hx⟩, rfl⟩
  have hp (x : Site 5) : (pairsAt D x).Finite := by
    apply ((hs x).biUnion (fun v _ ↦ finite_incident_candidates
      (hr := root_mem_ordinaryTree (kestenDegree ω.1)) (f := z.1) (M := z.2) v)).subset
    rintro e ⟨he, h₁ | h₂⟩
    · have hv : terminalStar e.1 ∈ D.network.endpoints e := Sym2.mem_iff.mpr (Or.inl rfl)
      exact Set.mem_biUnion (x := terminalStar e.1) ⟨candidate_endpoints_mem he hv, h₁⟩ ⟨he, hv⟩
    · have hv : terminalStar e.2 ∈ D.network.endpoints e := Sym2.mem_iff.mpr (Or.inr rfl)
      exact Set.mem_biUnion (x := terminalStar e.2) ⟨candidate_endpoints_mem he hv, h₂⟩ ⟨he, hv⟩
  refine ⟨hs, hp, ?_⟩
  intro e he
  have h₁ : terminalStar e.1 ∈ D.network.endpoints e := Sym2.mem_iff.mpr (Or.inl rfl)
  have h₂ : terminalStar e.2 ∈ D.network.endpoints e := Sym2.mem_iff.mpr (Or.inr rfl)
  refine ⟨candidate_endpoints_mem he h₁, candidate_endpoints_mem he h₂, ?_⟩
  obtain ⟨⟨v,u⟩, huv, rfl⟩ := he
  exact (drawPairs_opposite z.2 huv).2.2

private theorem exteriorGeometry_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : Five.CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, ExteriorGeometry D := by
  have hbad : MeasurableSet {D | ¬ ExteriorGeometry D} := measurableSet_exteriorGeometry.compl
  rw [ae_iff, observation_marginal_of_rootNormalized hDis hNorm hbad]
  have hz : (fun ω ↦ Five.observationGivenTree ω {D | ¬ ExteriorGeometry D}) =ᵐ[spatialLaw p 5]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [finite_particles_at_all_sites p (by decide) (0 : Site 5)] with ω hw
    unfold Five.observationGivenTree
    split
    · rename_i hf
      erw [Measure.map_apply (Five.measurable_observed ω) hbad]
      have he : Five.observed ω ⁻¹' {D | ¬ ExteriorGeometry D} = ∅ := by
        ext z
        simp [exteriorGeometry_observed ω z hw]
      erw [he, measure_empty]
    · rfl
  erw [lintegral_congr_ae hz, lintegral_zero]

private theorem stars_in_box_finite {D : Observations 5} (hD : ExteriorGeometry D) (s : ℝ) (hs : 0 ≤ s) :
    {v ∈ D.stars | dist v.2 0 ≤ s}.Finite := by
  apply ((latticeCube (0 : Site 5) s).finite_toSet.biUnion (fun x _ ↦ hD.starsFinite x)).subset
  intro v hv
  exact Set.mem_biUnion (x := v.2)
    ((mem_latticeCube_iff_dist_le _ _ hs).mpr ((dist_comm (0 : Site 5) v.2).le.trans hv.2))
    ⟨hv.1, rfl⟩

private abbrev Window := Site 5 × ℚ × ℚ

private def inWindow (w : Window) (v : NamedStar) : Prop :=
  v.2 = w.1 ∧ (w.2.1 : ℝ) < (v.1 : ℝ) ∧ (v.1 : ℝ) < (w.2.2 : ℝ)

private theorem measurableSet_inWindow {X : Type*} [MeasurableSpace X]
    (w : Window) {f : X → NamedStar} (hf : Measurable f) :
    MeasurableSet {z | inWindow w (f z)} := by
  have hn := (measurable_subtype_coe (p := Set.Icc (0 : ℝ) 1)).comp (measurable_fst.comp hf)
  exact (measurableSet_eq_fun (measurable_snd.comp hf) measurable_const).inter
    ((measurableSet_lt measurable_const hn).inter (measurableSet_lt hn measurable_const))

private def windowFlag (w : Window) (v : NamedStar) : ℝ≥0∞ :=
  if inWindow w v then 1 else 0

private theorem measurable_windowFlag (w : Window) : Measurable (windowFlag w) :=
  Measurable.ite (measurableSet_inWindow w measurable_id) measurable_const measurable_const

def edgeVertex (e : NamedEdge 5) (b : Bool) : NamedStar :=
  terminalStar (if b then e.1 else e.2)

private theorem measurable_edgeVertex (b : Bool) : Measurable (fun e ↦ edgeVertex e b) := by
  cases b
  · exact measurable_terminalStar.comp measurable_snd
  · exact measurable_terminalStar.comp measurable_fst

private def windowPart (w : Window) (outgoing : Bool) (e : NamedEdge 5) (t : TestInput) : ℝ≥0∞ :=
  windowFlag w (edgeVertex e outgoing) * crossingTest (fun _ ↦ e) true t +
    windowFlag w (edgeVertex e (!outgoing)) * crossingTest (fun _ ↦ e) false t

private theorem crossingTest_const_eq (e : NamedEdge 5) (b : Bool) (t : TestInput) :
    crossingTest (fun _ ↦ e) b t = if t.edge = e ∧ forwardCrosses t.rootSide e b then 1 else 0 := rfl

private def windowTest (w : Window) (outgoing : Bool) (t : TestInput) : ℝ≥0∞ :=
  if t.edge ∈ t.observations.pairs then windowPart w outgoing t.edge t else 0

private def rootWindow (w : Window) (D : Observations 5) : ℝ≥0∞ :=
  windowFlag w (D.root, 0)

private def rootWindowTest (w : Window) (t : TestInput) : ℝ≥0∞ :=
  rootWindow w t.observations * rootHit t

private theorem measurable_windowTest (w : Window) (b : Bool) : measurableTest (windowTest w b) := by
  let e (z : TestCode) := z.2.2.2.2.2
  let a (z : TestCode) := z.2.2.2.2.1
  let p (z : TestCode) := z.2.2.2.1
  have he : Measurable e := by unfold e; fun_prop
  have ha : Measurable a := by unfold a; fun_prop
  have hp : Measurable p := by unfold p; fun_prop
  have hcross (c : Bool) : Measurable (fun z : TestCode ↦
      crossingTest (fun _ ↦ e z) c (decodeTest z)) := by
    have hh (z : TestCode) : crossingTest (fun _ ↦ e z) c (decodeTest z) =
        if forwardCrosses (listed (a z)) (e z) c then 1 else 0 := by
      change (if e z = e z ∧ forwardCrosses (listed (a z)) (e z) c then 1 else 0) = _
      simp
    simp_rw [hh]
    exact Measurable.ite (measurableSet_crosses ha he c) measurable_const measurable_const
  apply Measurable.ite (measurableSet_listed hp he) _ measurable_const
  exact (((measurable_windowFlag w).comp ((measurable_edgeVertex b).comp he)).mul (hcross true)).add
    (((measurable_windowFlag w).comp ((measurable_edgeVertex (!b)).comp he)).mul (hcross false))

private theorem measurable_rootWindowTest (w : Window) : measurableTest (rootWindowTest w) := by
  let e (z : TestCode) := z.2.2.2.2.2
  let r (z : TestCode) := z.2.2.1
  have he : Measurable e := by unfold e; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  apply ((measurable_windowFlag w).comp (hr.prodMk measurable_const)).mul
  apply Measurable.ite _ measurable_const measurable_const
  have hn := measurable_fst.comp measurable_terminalStar
  exact (measurableSet_eq_fun (hn.comp (measurable_fst.comp he)) hr).union
    (measurableSet_eq_fun (hn.comp (measurable_snd.comp he)) hr)

private theorem measurable_markDirection (D : Observations 5) (e : NamedEdge 5) (b : Bool) :
    Measurable (fun m : CutMark ↦ crossingTest (fun _ ↦ e) b ⟨D, m.rootSide, m.edge⟩) := by
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {z : Slots Name × NamedEdge 5 |
    z.2 = e ∧ forwardCrosses (listed z.1) e b}
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter
    (measurableSet_crosses measurable_fst measurable_const b)

private theorem measurable_markRootWindow (w : Window) (D : Observations 5) :
    Measurable (fun m : CutMark ↦ rootWindowTest w ⟨D, m.rootSide, m.edge⟩) := by
  have h : Measurable (fun m : CutMark ↦ rootHit ⟨D, m.rootSide, m.edge⟩) := by
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet {z : Slots Name × NamedEdge 5 |
      z.2.1.carrier = D.root ∨ z.2.2.carrier = D.root}
    have hn := measurable_fst.comp measurable_terminalStar
    exact (measurableSet_eq_fun (hn.comp (measurable_fst.comp measurable_snd)) measurable_const).union
      (measurableSet_eq_fun (hn.comp (measurable_snd.comp measurable_snd)) measurable_const)
  exact (measurable_const (a := rootWindow w D)).mul h

def namedSpineStar (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1)) (n : ℕ) : NamedStar :=
  (f (.inl ⟨spine ω.1 n, spine_mem_kestenTree ω.1 n, spine_isStar ω.1 n⟩), spatialSpine 0 ω n)

private theorem namedSpineStar_zero (ω : SpatialSample 5) (z : Five.Draw ω) :
    namedSpineStar ω z.1 0 = ((Five.observed ω z).root, 0) :=
  Prod.ext (congrArg z.1 (congrArg Sum.inl (Subtype.ext rfl))) (position_nil _ _)

private theorem namedSpineStar_name_injective (ω : SpatialSample 5)
    (f : TreeNames (kestenTree ω.1)) (hf : Function.Injective f) :
    Function.Injective (fun n ↦ (namedSpineStar ω f n).1) := by
  intro n k h
  have he := congrArg (fun v : Star (kestenTree ω.1) ↦ v.val.length) (Sum.inl.inj (hf h))
  simpa only [length_spine] using he

private theorem namedSpineStar_parent (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1)) (n : ℕ) :
    terminalStar (namedTerminal (position 0 ω.2) f (spineParentTerminal ω.1 n)) = namedSpineStar ω f n := by
  refine Prod.ext (congrArg f (congrArg Sum.inl (Subtype.ext (spineParentTerminal_carrier ω.1 n)))) ?_
  exact congrArg (position 0 ω.2) (spineParentTerminal_carrier ω.1 n)

private theorem namedSpineStar_child (ω : SpatialSample 5) (f : TreeNames (kestenTree ω.1)) (n : ℕ) :
    terminalStar (namedTerminal (position 0 ω.2) f (spineChildTerminal ω.1 n)) = namedSpineStar ω f (n+1) := by
  refine Prod.ext (congrArg f (congrArg Sum.inl (Subtype.ext (spineChildTerminal_carrier ω.1 n)))) ?_
  exact congrArg (position 0 ω.2) (spineChildTerminal_carrier ω.1 n)

def actualMark (ω : SpatialSample 5) (z : Five.Draw ω) (n : ℕ) : TestInput :=
  ⟨Five.observed ω z, kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩

private theorem spine_carrier_sides (ω : SpatialSample 5) (z : Five.Draw ω)
    (hf : Function.Injective z.1) (n : ℕ) :
    (namedSpineStar ω z.1 n).1 ∈ kestenRootSide ω.1 z.1 n ∧
      (namedSpineStar ω z.1 (n+1)).1 ∉ kestenRootSide ω.1 z.1 n := by
  rw [← namedSpineStar_parent, ← namedSpineStar_child ω z.1 n]
  exact ⟨(mem_kestenRootSide_iff ω.1 z.1 hf n _).mpr (spineParent_mem_rootSideStars ω.1 n),
    mt (mem_kestenRootSide_iff ω.1 z.1 hf n _).mp (spineChild_notMem_rootSideStars ω.1 n)⟩

private theorem windowTest_actualMark (w : Window) (b : Bool) (ω : SpatialSample 5) (z : Five.Draw ω)
    (hi : Function.Injective z.1) (n : ℕ) (he : namedSpineEdge ω z.1 n ∈ (Five.observed ω z).pairs) :
    windowTest w b (actualMark ω z n) = windowFlag w (namedSpineStar ω z.1 (if b then n else n+1)) := by
  have h := spine_carrier_sides ω z hi n
  let p := namedTerminal (position 0 ω.2) z.1 (spineParentTerminal ω.1 n)
  let q := namedTerminal (position 0 ω.2) z.1 (spineChildTerminal ω.1 n)
  have hp : terminalStar p = namedSpineStar ω z.1 n := namedSpineStar_parent ω z.1 n
  have hq : terminalStar q = namedSpineStar ω z.1 (n+1) := namedSpineStar_child ω z.1 n
  have hp' : p.carrier ∈ kestenRootSide ω.1 z.1 n := by
    change (terminalStar p).1 ∈ _
    rw [hp]
    exact h.1
  have hq' : q.carrier ∉ kestenRootSide ω.1 z.1 n := by
    change (terminalStar q).1 ∉ _
    rw [hq]
    exact h.2
  have hh : namedSpineEdge ω z.1 n = (p,q) ∨ namedSpineEdge ω z.1 n = (q,p) := by
    unfold namedSpineEdge
    dsimp only
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [windowTest, ite_eq_left (show (actualMark ω z n).edge ∈
    (actualMark ω z n).observations.pairs from he)]
  rcases hh with hn | hn <;> cases b <;>
    simp [windowPart, actualMark, hn, crossingTest_const_eq, forwardCrosses, edgeVertex, hp, hq, hp', hq']

private theorem rootWindowTest_actualMark (w : Window) (ω : SpatialSample 5) (z : Five.Draw ω)
    (hi : Function.Injective z.1) (n : ℕ) :
    rootWindowTest w (actualMark ω z n) = if n = 0 then rootWindow w (Five.observed ω z) else 0 := by
  have hr (k : ℕ) : (namedSpineStar ω z.1 k).1 = (Five.observed ω z).root ↔ k = 0 := by
    rw [← show (namedSpineStar ω z.1 0).1 = (Five.observed ω z).root from
      congrArg Prod.fst (namedSpineStar_zero ω z)]
    exact (namedSpineStar_name_injective ω z.1 hi).eq_iff
  have hp := congrArg Prod.fst (namedSpineStar_parent ω z.1 n)
  have hq := congrArg Prod.fst (namedSpineStar_child ω z.1 n)
  unfold rootWindowTest rootHit actualMark namedSpineEdge
  dsimp only
  split <;> simp only [terminalStar] at hp hq <;> simp [hp, hq, hr]

private theorem tsum_spineWindow_le_localTime (w : Window) (b : Bool) (ω : SpatialSample 5)
    (f : TreeNames (kestenTree ω.1)) :
    (∑' n : ℕ, windowFlag w (namedSpineStar ω f (if b then n else n+1))) ≤
      particleLocalTime 0 ω w.1 := by
  let index (n : ℕ) := if b then n else n+1
  let loc (v : List ℕ) : ℝ≥0∞ := if v ∈ kestenTree ω.1 ∧ position 0 ω.2 v = w.1 then 1 else 0
  have hi : Function.Injective (fun n ↦ spine ω.1 (index n)) := by
    intro n k he
    have hlen : index n = index k := by simpa only [length_spine] using congrArg List.length he
    cases b <;> simpa [index] using hlen
  calc
    _ ≤ ∑' n, loc (spine ω.1 (index n)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      change windowFlag w (namedSpineStar ω f (index n)) ≤ loc (spine ω.1 (index n))
      by_cases h : inWindow w (namedSpineStar ω f (index n))
      · have hs : position 0 ω.2 (spine ω.1 (index n)) = w.1 := h.1
        simp [windowFlag, h, loc, spine_mem_kestenTree, hs]
      · simp [windowFlag, h]
    _ ≤ ∑' v, loc v := ENNReal.tsum_comp_le_tsum_of_injective hi loc
    _ = _ := rfl

private theorem kestenValue_windowTest_le (p : CriticalOffspring) (w : Window) (b : Bool) :
    ∀ᵐ ω ∂spatialLaw p 5, kestenValue (onObservation Set.univ (windowTest w b)) ω ≤
      particleLocalTime 0 ω w.1 := by
  filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
  unfold kestenValue
  erw [dif_pos hf]
  change (∫⁻ z : Five.Draw ω, ∑' n, onObservation Set.univ (windowTest w b) (actualMark ω z n)
    ∂Five.drawLaw ω hf) ≤ _
  rw [← show (∫⁻ _z : Five.Draw ω, particleLocalTime 0 ω w.1 ∂Five.drawLaw ω hf) =
    particleLocalTime 0 ω w.1 by
      change (∫⁻ _z : Five.Draw ω, particleLocalTime 0 ω w.1
        ∂treeRandomization (Five.TreeSet ω) (Five.SiteMap ω) hf) = _
      rw [lintegral_const, measure_univ, mul_one]]
  apply lintegral_mono_ae
  filter_upwards [treeRandomization_good (Five.TreeSet ω) (Five.SiteMap ω) hf,
    namedSpineEdge_crossing_ae ω hf] with z hz hc
  simpa only [onObservation, Set.mem_univ, ite_true, windowTest_actualMark w b ω z hz.1 _ (hc _).1]
    using tsum_spineWindow_le_localTime w b ω z.1

private theorem kestenValue_window_balance (p : CriticalOffspring) (w : Window) (S : Set (Observations 5)) :
    ∀ᵐ ω ∂spatialLaw p 5, kestenValue (onObservation S (windowTest w true)) ω =
      kestenValue (onObservation S (fun t ↦ windowTest w false t + rootWindowTest w t)) ω := by
  filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
  unfold kestenValue
  erw [dif_pos hf, dif_pos hf]
  apply lintegral_congr_ae
  filter_upwards [treeRandomization_good (Five.TreeSet ω) (Five.SiteMap ω) hf,
    namedSpineEdge_crossing_ae ω hf] with z hz hc
  change (∑' n, onObservation S (windowTest w true) (actualMark ω z n)) =
    ∑' n, onObservation S (fun t ↦ windowTest w false t + rootWindowTest w t) (actualMark ω z n)
  by_cases hD : Five.observed ω z ∈ S
  · have hterm (n : ℕ) (b : Bool) := windowTest_actualMark w b ω z hz.1 n (hc n).1
    have hl (n : ℕ) : (actualMark ω z n).observations ∈ S := hD
    simp only [onObservation, hl, ite_true, hterm, Bool.false_eq_true, ite_false,
      rootWindowTest_actualMark w ω z hz.1, ENNReal.tsum_add]
    rw [tsum_eq_single 0 (f := fun n : ℕ ↦ if n = 0 then rootWindow w (Five.observed ω z) else 0)]
    · rw [ite_eq_left rfl, tsum_eq_zero_add' ENNReal.summable, namedSpineStar_zero]
      exact add_comm _ _
    · intro n hn
      exact ite_eq_right hn
  · have hl (n : ℕ) : (actualMark ω z n).observations ∉ S := hD
    simp [onObservation, hl]

private theorem conditional_window_balance_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : Five.CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ w : Window,
      conditionalCutMean K (windowTest w true) D =
        conditionalCutMean K (windowTest w false) D + rootWindow w D ∧
      ∀ b : Bool, conditionalCutMean K (windowTest w b) D ≠ ⊤ := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  refine ae_all_iff.mpr fun w ↦ ?_
  let Φ : TestInput → ℝ≥0∞ := fun t ↦ windowTest w false t + rootWindowTest w t
  have hΦ : measurableTest Φ := (measurable_windowTest w false).add (measurable_rootWindowTest w)
  have heq : conditionalCutMean K (windowTest w true) =ᵐ[Q] conditionalCutMean K Φ := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (hDis.measurable_mean _ (measurable_windowTest w true)) (hDis.measurable_mean _ hΦ)
    intro S hS _
    rw [hDis.setIntegral _ (measurable_windowTest w true) _ hS, hDis.setIntegral _ hΦ _ hS]
    exact lintegral_congr_ae (kestenValue_window_balance p w S)
  have hfinite (b : Bool) : ∀ᵐ D ∂Q, conditionalCutMean K (windowTest w b) D < ⊤ := by
    apply ae_lt_top' (hDis.measurable_mean _ (measurable_windowTest w b))
    apply LT.lt.ne
    rw [← Measure.restrict_univ (μ := Q),
      hDis.setIntegral _ (measurable_windowTest w b) _ MeasurableSet.univ]
    obtain ⟨C, _, hC⟩ := meanLocalTime_pointwise p (d := 5) (by decide)
    exact (lintegral_mono_ae (kestenValue_windowTest_le p w b)).trans_lt
      ((hC 0 w.1).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [heq, hNorm, ae_all_iff.mpr hfinite] with D hEq hRoot hFin
  refine ⟨hEq.trans ?_, fun b ↦ (hFin b).ne⟩
  have hr : conditionalCutMean K (rootWindowTest w) D =
      rootWindow w D * conditionalCutMean K rootHit D := by
    unfold conditionalCutMean rootWindowTest
    exact lintegral_const_mul' (rootWindow w D) _ (by unfold rootWindow windowFlag; split <;> simp)
  change (∫⁻ m, windowTest w false ⟨D, m.rootSide, m.edge⟩ +
    rootWindowTest w ⟨D, m.rootSide, m.edge⟩ ∂K D) = _
  rw [lintegral_add_right _ (measurable_markRootWindow w D)]
  change conditionalCutMean K (windowTest w false) D + conditionalCutMean K (rootWindowTest w) D = _
  rw [hr, hRoot, mul_one]

def candidatesAt (D : Observations 5) (x : Site 5) : Set (Five.Candidate D) :=
  {e | e.val.1.site = x ∨ e.val.2.site = x}

private theorem candidatesAt_finite {D : Observations 5} (hD : ExteriorGeometry D) (x : Site 5) :
    (candidatesAt D x).Finite :=
  ((hD.pairsFinite x).preimage (f := fun e : Five.Candidate D ↦ e.val) Subtype.val_injective.injOn).subset
    (fun e he ↦ ⟨e.property, he⟩)

def directionMean (K : Five.CutIntensity) (D : Observations 5) (e : NamedEdge 5) (b : Bool) :=
  conditionalCutMean K (crossingTest (fun _ ↦ e) b) D

private def partMean (K : Five.CutIntensity) (D : Observations 5) (w : Window) (b : Bool)
    (e : NamedEdge 5) : ℝ≥0∞ :=
  windowFlag w (edgeVertex e b) * directionMean K D e true +
    windowFlag w (edgeVertex e (!b)) * directionMean K D e false

private theorem conditional_windowTest_eq_sum (K : Five.CutIntensity) (D : Observations 5)
    (w : Window) (b : Bool) (hD : ExteriorGeometry D) :
    conditionalCutMean K (windowTest w b) D =
      ∑ e ∈ (candidatesAt_finite hD w.1).toFinset, partMean K D w b e.val := by
  let F := (candidatesAt_finite hD w.1).toFinset
  let part (e : Five.Candidate D) (m : CutMark) :=
    windowPart w b e.val ⟨D, m.rootSide, m.edge⟩
  have hpart (e : Five.Candidate D) : Measurable (part e) :=
    (measurable_const.mul (measurable_markDirection D e.val true)).add
      (measurable_const.mul (measurable_markDirection D e.val false))
  have hz (e : Five.Candidate D) (m : CutMark) (h : m.edge ≠ e.val) : part e m = 0 := by
    simp [part, windowPart, crossingTest_const_eq, h]
  have hsum (m : CutMark) : windowTest w b ⟨D, m.rootSide, m.edge⟩ = ∑ e ∈ F, part e m := by
    by_cases hm : m.edge ∈ D.pairs
    · let e : Five.Candidate D := ⟨m.edge, hm⟩
      have ht : windowTest w b ⟨D, m.rootSide, m.edge⟩ = part e m := by
        simp only [windowTest, ite_eq_left hm]
        rfl
      rw [ht, Finset.sum_eq_single e]
      · intro j _ hne
        exact hz j m (fun h ↦ hne (Subtype.ext h.symm))
      · intro hnot
        have hn : ¬(m.edge.1.site = w.1 ∨ m.edge.2.site = w.1) := fun h ↦
          hnot ((candidatesAt_finite hD w.1).mem_toFinset.mpr h)
        cases b <;> simp [part, e, windowPart, edgeVertex, windowFlag, inWindow, terminalStar,
          (not_or.mp hn).1, (not_or.mp hn).2]
    · rw [show windowTest w b ⟨D, m.rootSide, m.edge⟩ = 0 by simp [windowTest, hm]]
      exact (Finset.sum_eq_zero fun e _ ↦ hz e m (fun h ↦ hm (h.symm ▸ e.property))).symm
  unfold conditionalCutMean
  simp_rw [hsum]
  rw [lintegral_finsetSum _ (fun e _ ↦ hpart e)]
  apply Finset.sum_congr rfl
  intro e _
  change (∫⁻ m, part e m ∂K D) = partMean K D w b e.val
  let d (b : Bool) (m : CutMark) := crossingTest (fun _ ↦ e.val) b ⟨D, m.rootSide, m.edge⟩
  let a := windowFlag w (edgeVertex e.val b)
  let c := windowFlag w (edgeVertex e.val (!b))
  have h₁ : Measurable (d true) := measurable_markDirection D e.val true
  have h₂ : Measurable (d false) := measurable_markDirection D e.val false
  change (∫⁻ m, a * d true m + c * d false m ∂K D) = _
  have h₁' : Measurable (fun m ↦ a * d true m) := measurable_const.mul h₁
  rw [lintegral_add_left h₁' (fun m ↦ c * d false m), lintegral_const_mul a h₁,
    lintegral_const_mul c h₂]
  rfl

private theorem rational_window_isolates (D : Observations 5) (hD : ExteriorGeometry D)
    (v : NamedStar) :
    ∃ w : Window, w.1 = v.2 ∧
      (∀ x ∈ D.stars, inWindow w x ↔ x = v) ∧ (inWindow w (D.root, 0) ↔ (D.root, 0) = v) := by
  let F := insert (D.root, (0 : Site 5)) (starsAt D v.2)
  let otherNames : Set ℝ := (fun x : NamedStar ↦ (x.1 : ℝ)) '' (F \ {x | x.1 = v.1})
  have hf : otherNames.Finite := (((hD.starsFinite v.2).insert _).sdiff).image _
  have hmem : (v.1 : ℝ) ∈ otherNamesᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (Subtype.ext he)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl _ hmem
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show (v.1 : ℝ) - r < (v.1 : ℝ) by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show (v.1 : ℝ) < (v.1 : ℝ) + r by linarith)
  let w : Window := (v.2, a, b)
  have prove (x : NamedStar) (hx : x.2 = v.2 → x ∈ F) : inWindow w x ↔ x = v := by
    constructor
    · rintro ⟨hs, h₁, h₂⟩
      by_contra hne
      have hname : x.1 ≠ v.1 := fun h ↦ hne (Prod.ext h hs)
      have hball : (x.1 : ℝ) ∈ Metric.ball (v.1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith only [ha₁, h₁], by linarith only [hb₂, h₂]⟩
      exact hsub hball ⟨x, ⟨hx hs, hname⟩, rfl⟩
    · rintro rfl
      exact ⟨rfl, ha₂, hb₁⟩
  exact ⟨w, rfl, fun x hx ↦ prove x (fun hs ↦ Set.mem_insert_of_mem _ ⟨hx, hs⟩),
    prove _ (fun _ ↦ Set.mem_insert _ _)⟩

def currentAt (D : Observations 5) (J : Five.Candidate D → ℝ)
    (v : NamedStar) (e : Five.Candidate D) : ℝ :=
  (if edgeVertex e.val true = v then J e else 0) -
    (if edgeVertex e.val false = v then J e else 0)

/-- The conditional divergence at every star, as in lines 856–858.
The countable windows isolate each star on the same full-measure event. -/
private theorem current_divergence_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : Five.CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ (hD : ExteriorGeometry D) (v : NamedStar),
      (∑ e ∈ (candidatesAt_finite hD v.2).toFinset, currentAt D (Five.current K D) v e) =
        if (D.root, 0) = v then 1 else 0 := by
  filter_upwards [conditional_window_balance_ae hDis hNorm] with D hbalance
  intro hD v
  obtain ⟨w, hw, hiso, hroot⟩ := rational_window_isolates D hD v
  let F := (candidatesAt_finite hD v.2).toFinset
  let m (b : Bool) (e : Five.Candidate D) := partMean K D w b e.val
  have hsum (b : Bool) : conditionalCutMean K (windowTest w b) D = ∑ e ∈ F, m b e := by
    rw [conditional_windowTest_eq_sum K D w b hD]
    simp only [F, m, hw]
  have hfin (b : Bool) : (∑ e ∈ F, m b e) ≠ ⊤ := hsum b ▸ (hbalance w).2 b
  have hterm (b : Bool) (e : Five.Candidate D) (he : e ∈ F) : m b e ≠ ⊤ :=
    (ENNReal.sum_lt_top.mp (lt_top_iff_ne_top.mpr (hfin b)) e he).ne
  have hflag (e : Five.Candidate D) (b : Bool) :
      windowFlag w (edgeVertex e.val b) = if edgeVertex e.val b = v then 1 else 0 := by
    have hstar : edgeVertex e.val b ∈ D.stars := by
      cases b
      · exact (hD.endpoints e.val e.property).2.1
      · exact (hD.endpoints e.val e.property).1
    exact if_congr (hiso _ hstar) rfl rfl
  have hval (e : Five.Candidate D) (he : e ∈ F) :
      (m true e).toReal - (m false e).toReal = currentAt D (Five.current K D) v e := by
    have ht := ENNReal.add_ne_top.mp (hterm true e he)
    have hf := ENNReal.add_ne_top.mp (hterm false e he)
    change (partMean K D w true e.val).toReal - (partMean K D w false e.val).toReal = _
    unfold partMean
    rw [ENNReal.toReal_add ht.1 ht.2, ENNReal.toReal_add hf.1 hf.2]
    simp only [Bool.not_true, Bool.not_false, hflag, ENNReal.toReal_mul]
    unfold currentAt Five.current spineCurrent directionMean
    split_ifs <;> simp
  have hr : (rootWindow w D).toReal = if (D.root, 0) = v then 1 else 0 := by
    simp only [rootWindow, windowFlag, hroot]
    split <;> simp
  have hne : rootWindow w D ≠ ⊤ := by unfold rootWindow windowFlag; split <;> simp
  have hb := (hbalance w).1
  rw [hsum true, hsum false] at hb
  have he := congrArg ENNReal.toReal hb
  rw [ENNReal.toReal_add (hfin false) hne, ENNReal.toReal_sum (hterm true),
    ENNReal.toReal_sum (hterm false), hr] at he
  calc
    _ = ∑ e ∈ F, ((m true e).toReal - (m false e).toReal) :=
      Finset.sum_congr rfl (fun e he' ↦ (hval e he').symm)
    _ = _ := by rw [Finset.sum_sub_distrib, he, add_sub_cancel_left]

private theorem iInf_farInverse_eq_zero_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : Five.CutIntensity} (hDis : RepresentsCutIntensity p Q K) {C : ℝ}
    (hbound : ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, conditionalCutMean K (farInverse s) D ∂Q) ≤ ENNReal.ofReal (C / (1 + s))) :
    ∀ᵐ D ∂Q, (⨅ n : ℕ, conditionalCutMean K (farInverse n) D) = 0 := by
  let X (n : ℕ) := conditionalCutMean K (farInverse n)
  let L (D : Observations 5) := ⨅ n : ℕ, X n D
  have hm : AEMeasurable L Q :=
    AEMeasurable.iInf fun n ↦ hDis.measurable_mean _ (measurable_farInverse n)
  apply (lintegral_eq_zero_iff' hm).mp
  by_contra hz
  obtain ⟨b, hb, hbl⟩ := exists_between (pos_iff_ne_zero.mpr hz)
  have hbTop : b ≠ ⊤ := (hbl.trans_le le_top).ne
  have hbReal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbTop
  obtain ⟨n, hn⟩ := exists_nat_gt (C / b.toReal)
  have hsmall : C / (1 + (n : ℝ)) < b.toReal := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hbReal).mp hn
    nlinarith only [hh, hbReal]
  have hlt : ENNReal.ofReal (C / (1 + (n : ℝ))) < b := by
    rw [← ENNReal.ofReal_toReal hbTop]
    exact (ENNReal.ofReal_lt_ofReal_iff hbReal).mpr hsmall
  exact (not_lt_of_ge ((lintegral_mono (fun D ↦ iInf_le (fun n ↦ X n D) n)).trans
    (hbound n (by positivity)))) (hlt.trans hbl)

private theorem potential_superlevels_finite {K : Five.CutIntensity} {D : Observations 5}
    (hD : ExteriorGeometry D) (hdecay : (⨅ n : ℕ, conditionalCutMean K (farInverse n) D) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    {v ∈ D.stars | ε < (crossingPotential K D v.1).toReal}.Finite := by
  have hex : ∃ n : ℕ, conditionalCutMean K (farInverse n) D < ENNReal.ofReal ε := by
    by_contra! h
    have hn := le_iInf h
    rw [hdecay] at hn
    exact (ENNReal.ofReal_pos.mpr hε).not_ge hn
  obtain ⟨n, hn⟩ := hex
  have hf : conditionalCutMean K (farInverse n) D ≠ ⊤ := (hn.trans_le le_top).ne
  apply (stars_in_box_finite hD n (by positivity)).subset
  intro v hv
  refine ⟨hv.1, ?_⟩
  by_contra! hor
  have hle := potential_le_farInverse K D v hv.1 hor.le
  exact (not_lt_of_ge ((ENNReal.toReal_mono hf hle).trans
    ((ENNReal.lt_ofReal_iff_toReal_lt hf).mp hn).le)) hv.2

private def pairing (D : Observations 5) (J : Five.Candidate D → ℝ)
    (h : NamedStar → ℝ) (e : Five.Candidate D) : ℝ :=
  J e * (h (edgeVertex e.val true) - h (edgeVertex e.val false))

private theorem sum_pairing (D : Observations 5) (hD : ExteriorGeometry D)
    (J : Five.Candidate D → ℝ)
    (hdiv : ∀ v : NamedStar,
      (∑ e ∈ (candidatesAt_finite hD v.2).toFinset, currentAt D J v e) =
        if (D.root, 0) = v then 1 else 0)
    (h : NamedStar → ℝ) (hh : {v | h v ≠ 0}.Finite) :
    ∃ E : Finset (Five.Candidate D),
      (∑ e ∈ E, pairing D J h e) = h (D.root, 0) ∧ ∀ e ∉ E, pairing D J h e = 0 := by
  let V := hh.toFinset
  let incident (v : NamedStar) := (candidatesAt_finite hD v.2).toFinset
  let E := V.biUnion incident
  have hzero (v : NamedStar) (hv : v ∉ V) : h v = 0 :=
    not_not.mp (fun hne ↦ hv (hh.mem_toFinset.mpr hne))
  have hmem (e : Five.Candidate D) (b : Bool) (hv : edgeVertex e.val b ∈ V) : e ∈ E := by
    apply Finset.mem_biUnion.mpr
    refine ⟨_, hv, (candidatesAt_finite hD _).mem_toFinset.mpr ?_⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hpick (x : NamedStar) (a : ℝ) :
      (∑ v ∈ V, h v * (if x = v then a else 0)) = h x * a := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hx
      simp [hzero x hx]
  refine ⟨E, ?_, ?_⟩
  · calc
      _ = ∑ e ∈ E, ∑ v ∈ V, h v * currentAt D J v e := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [currentAt, mul_sub, Finset.sum_sub_distrib, hpick, pairing]
        ring
      _ = ∑ v ∈ V, h v * (if (D.root, 0) = v then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.mul_sum, ← hdiv v]
        congr 1
        symm
        apply Finset.sum_subset (fun e he ↦ Finset.mem_biUnion.mpr ⟨v, hv, he⟩)
        intro e _ he
        have hn : ¬(e.val.1.site = v.2 ∨ e.val.2.site = v.2) :=
          fun hsite ↦ he ((candidatesAt_finite hD v.2).mem_toFinset.mpr hsite)
        have h₁ : edgeVertex e.val true ≠ v := fun H ↦ hn (Or.inl (congrArg Prod.snd H))
        have h₂ : edgeVertex e.val false ≠ v := fun H ↦ hn (Or.inr (congrArg Prod.snd H))
        simp [currentAt, h₁, h₂]
      _ = _ := by rw [hpick, mul_one]
  · intro e he
    simp [pairing, hzero _ (fun hv ↦ he (hmem e true hv)), hzero _ (fun hv ↦ he (hmem e false hv))]

private def truncate (t ε x : ℝ) := max (min x t - ε) 0

private theorem truncate_mono (t ε : ℝ) : Monotone (truncate t ε) :=
  fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_right (min_le_min_right _ h) _)

/-- Finite-support summation by parts and the limit as the lower truncation
goes to zero, for every finite set of edges below the upper truncation. -/
private theorem sum_energy_below {D : Observations 5} (hD : ExteriorGeometry D)
    (J : Five.Candidate D → ℝ) (g : NamedStar → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hgradient : ∀ e, J e = Five.conductance D e *
      (g (edgeVertex e.val true) - g (edgeVertex e.val false)))
    (hfinite : ∀ ε : ℝ, 0 < ε → {v ∈ D.stars | ε < g v}.Finite)
    (hdiv : ∀ v : NamedStar,
      (∑ e ∈ (candidatesAt_finite hD v.2).toFinset, currentAt D J v e) =
        if (D.root, 0) = v then 1 else 0)
    {t : ℝ} (ht : 0 ≤ t) (F : Finset (Five.Candidate D))
    (hF : ∀ e ∈ F, g (edgeVertex e.val true) ≤ t ∧ g (edgeVertex e.val false) ≤ t) :
    (∑ e ∈ F, J e ^ 2 / Five.conductance D e) ≤ t := by
  let f (ε : ℝ) (v : NamedStar) := if v ∈ D.stars then truncate t ε (g v) else 0
  have hends (e : Five.Candidate D) (b : Bool) : edgeVertex e.val b ∈ D.stars := by
    cases b
    · exact (hD.endpoints e.val e.property).2.1
    · exact (hD.endpoints e.val e.property).1
  have hbound (ε : ℝ) (hε : 0 < ε) : (∑ e ∈ F, pairing D J (f ε) e) ≤ t := by
    have hsup : {v | f ε v ≠ 0}.Finite := (hfinite ε hε).subset (fun v hv ↦ by
      by_contra! hn
      have hf : f ε v = 0 := by
        by_cases hv' : v ∈ D.stars
        · have hle : g v ≤ ε := le_of_not_gt (fun h ↦ hn ⟨hv', h⟩)
          have hh := sub_nonpos.mpr ((min_le_left (g v) t).trans hle)
          simp [f, hv', truncate, max_eq_right hh]
        · simp [f, hv']
      exact hv hf)
    obtain ⟨E, hE, hzero⟩ := sum_pairing D hD J hdiv (f ε) hsup
    have hnon (e : Five.Candidate D) : 0 ≤ pairing D J (f ε) e := by
      simp only [pairing, f, hends, ite_true, hgradient, mul_assoc]
      apply mul_nonneg (by unfold Five.conductance; positivity)
      rcases le_total (g (edgeVertex e.val true)) (g (edgeVertex e.val false)) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (truncate_mono t ε h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (truncate_mono t ε h))
    calc
      _ ≤ ∑ e ∈ F ∪ E, pairing D J (f ε) e :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun e _ _ ↦ hnon e)
      _ = ∑ e ∈ E, pairing D J (f ε) e :=
        (Finset.sum_subset Finset.subset_union_right (fun e _ he ↦ hzero e he)).symm
      _ = f ε (D.root, 0) := hE
      _ ≤ t := by
        unfold f truncate
        split
        · exact max_le (sub_le_self _ hε.le |>.trans (min_le_right _ _)) ht
        · exact ht
  let ε (n : ℕ) := (1 / 2 : ℝ)^n
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend (v : NamedStar) (hv : v ∈ D.stars) (hle : g v ≤ t) :
      Tendsto (fun n ↦ f (ε n) v) atTop (𝓝 (g v)) := by
    simpa only [f, hv, ite_true, truncate, min_eq_left hle, sub_zero, max_eq_left (hg v)] using
      ((tendsto_const_nhds (x := min (g v) t)).sub hε₀).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hl : Tendsto (fun n ↦ ∑ e ∈ F, pairing D J (f (ε n)) e) atTop
      (𝓝 (∑ e ∈ F, J e * (g (edgeVertex e.val true) - g (edgeVertex e.val false)))) := by
    apply tendsto_finsetSum
    intro e he
    exact tendsto_const_nhds.mul
      ((htend _ (hends e true) (hF e he).1).sub (htend _ (hends e false) (hF e he).2))
  have heq (e : Five.Candidate D) :
      J e ^ 2 / Five.conductance D e =
        J e * (g (edgeVertex e.val true) - g (edgeVertex e.val false)) := by
    rw [hgradient e]
    by_cases h : Five.conductance D e = 0
    · simp [h]
    · field_simp
  simp_rw [heq]
  exact le_of_tendsto hl (Eventually.of_forall fun n ↦ hbound (ε n) (by dsimp [ε]; positivity))

end BRW.Cut

namespace BRW.Five

open Cut

private theorem rho_le_endpoint_dist {D : Observations 5} (hD : ExteriorGeometry D) (e : Candidate D) :
    rho (project e) ≤ dist e.val.1.site 0 ∧ rho (project e) ≤ dist e.val.2.site 0 := by
  have he : project e = s(e.val.1.site, e.val.2.site) :=
    congrArg (fun x ↦ s(e.val.1.site, x)) (hD.endpoints e.val e.property).2.2
  rcases Sym2.eq_iff.mp ((bondEnds_mk (project e)).trans he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp only [rho, h₁, h₂]
  · exact ⟨min_le_left _ _, min_le_right _ _⟩
  · exact ⟨min_le_right _ _, min_le_left _ _⟩

private theorem outsideEnergy_le_farInverse {K : CutIntensity} {D : Observations 5}
    (hD : ExteriorGeometry D) (hGrad : current K D = potentialCurrent K D)
    (hDiv : ∀ v : NamedStar,
      (∑ e ∈ (candidatesAt_finite hD v.2).toFinset, currentAt D (current K D) v e) =
        if (D.root, 0) = v then 1 else 0)
    (hdecay : (⨅ n : ℕ, conditionalCutMean K (farInverse n) D) = 0)
    (s : ℝ) (hf : conditionalCutMean K (farInverse s) D ≠ ⊤) :
    outsideEnergy D (potentialCurrent K D) s ≤ conditionalCutMean K (farInverse s) D := by
  let g (v : NamedStar) := (crossingPotential K D v.1).toReal
  let t := (conditionalCutMean K (farInverse s) D).toReal
  let E (e : Candidate D) := potentialCurrent K D e ^ 2 / conductance D e
  have hn (e : Candidate D) : 0 ≤ E e := by unfold E conductance; positivity
  rw [← show ENNReal.ofReal t = conditionalCutMean K (farInverse s) D from ENNReal.ofReal_toReal hf]
  change (∑' e : Candidate D, if s < rho (project e) then ENNReal.ofReal (E e) else 0) ≤ ENNReal.ofReal t
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hn e)]
  apply ENNReal.ofReal_le_ofReal
  rw [hGrad] at hDiv
  apply sum_energy_below hD (potentialCurrent K D) g (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ rfl) (fun _ ↦ potential_superlevels_finite hD hdecay) hDiv ENNReal.toReal_nonneg
  intro e he
  have hfar := (Finset.mem_filter.mp he).2
  have hsite := rho_le_endpoint_dist hD e
  have hstars := hD.endpoints e.val e.property
  exact ⟨ENNReal.toReal_mono hf (potential_le_farInverse K D _ hstars.1 (hfar.le.trans hsite.1)),
    ENNReal.toReal_mono hf (potential_le_farInverse K D _ hstars.2.1 (hfar.le.trans hsite.2))⟩

/-- Proposition 3.10 for the normalized conditional intensity of §3.4
(lines 723–727 and 856–858). The two cited estimates are the hypotheses
`OrdinaryRadiusTail` and `CubeHitMassBound`, from lines 598–603. -/
theorem outsideEstimate_proved
    {U : Type*} [MeasurableSpace U] {p : CriticalOffspring} {ν : Measure U}
    {view : U → Cut.SpatialTree 5} {Q : Measure (Observations 5)} {K : CutIntensity}
    (hCut : Cut.CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : Cut.PalmNormalized p ν view)
    (hDis : Cut.RepresentsCutIntensity p Q K) (hReg : Cut.GradientRegularity Q K)
    (hNorm : Cut.RootNormalized Q K)
    (hRadius : Cut.OrdinaryRadiusTail p) (hHit : Cut.CubeHitMassBound ν view) :
    OutsideEstimate Q id (potentialCurrent K) := by
  let _ := Cut.observation_probability_of_rootNormalized hDis hNorm
  obtain ⟨C, hC, hbound⟩ := lintegral_conditionalFarInverse_le hCut hView hPalm hDis hRadius hHit
  have hfinite (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ D ∂Q, conditionalCutMean K (farInverse s) D < ⊤ :=
    ae_lt_top' (hDis.measurable_mean _ (measurable_farInverse s))
      ((hbound s hs).trans_lt ENNReal.ofReal_lt_top).ne
  have hpot : ∀ᵐ D ∂Q, FinitePotentials K D := by
    filter_upwards [hfinite 0 le_rfl] with D hD e
    exact ⟨ne_top_of_le_ne_top hD.ne (potential_le_farInverse_zero K D e.val.1.carrier),
      ne_top_of_le_ne_top hD.ne (potential_le_farInverse_zero K D e.val.2.carrier)⟩
  have hGrad := current_eq_potentialCurrent_ae hCut hView hPalm hDis hReg hpot
  have hGeom := exteriorGeometry_ae hDis hNorm
  have hDiv := current_divergence_ae hDis hNorm
  have hDecay := iInf_farInverse_eq_zero_ae hDis hbound
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  apply le_trans (lintegral_mono_ae ?_) (hbound s hs)
  filter_upwards [hGeom, hGrad, hDiv, hDecay, hfinite s hs] with D hg hc hd hdec hf
  exact outsideEnergy_le_farInverse hg hc (hd hg) hdec s hf.ne

end BRW.Five

#print axioms BRW.Five.outsideEstimate_proved

namespace BRW.Cut

/-! Step 1 of Proposition 3.12 in the revised paper, equation (far-cuts). -/

variable {p : CriticalOffspring} {Q : Measure (Observations 5)}
variable {K : Observations 5 → Measure CutMark}

/-- At each start the root witnesses the cube hit. The conductance-weighted
crossing sum costs at most one, leaving the reciprocal visit count intact. -/
theorem visitForestValue_farInverse_le_inverseMass (p : CriticalOffspring)
    (s : ℝ) (t : OrdinarySample) (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    visitForestValue p (farInverse s) t ≤
      if ENNReal.ofReal s ≤ ordinaryRadius t then inverseMass p (Ord.radiusNat t) else 0 := by
  by_cases hs : ENNReal.ofReal s ≤ ordinaryRadius t
  · rw [ite_eq_left hs]
    have hr : (Ord.radiusNat t : ℝ≥0∞) = ordinaryRadius t :=
      Ord.radiusNat_spec_of_finite t ht
    unfold visitForestValue inverseMass atStarts
    refine Finset.sum_le_sum fun x hx ↦ lintegral_mono fun ω ↦ ?_
    have hhit : hitsCube (eternalTree x ω) (ordinaryRadius t) := by
      refine ⟨_, (originVertex x ω).property, ?_⟩
      rw [origin_site, ← hr, ← ENNReal.ofReal_natCast, dist_comm]
      exact ENNReal.ofReal_le_ofReal ((mem_latticeCube_iff_dist_le 0 x (by positivity)).mp hx)
    have hf := forestValue_farInverse_le s t (eternalTree x ω)
    rw [ite_eq_left ⟨hs, hhit⟩] at hf
    exact mul_le_of_le_one_right bot_le hf
  · have hz (u : SpatialTree 5) : forestValue (farInverse s) t u = 0 := by
      simpa [hs] using forestValue_farInverse_le s t u
    simp [visitForestValue, atStarts, hs, hz]

/-- Apply Lemma 3.6 at the integer radius of this finite ordinary tree. -/
theorem visitForestValue_farInverse_le {B : ℝ}
    (hB : ∀ r : ℕ, inverseMass p r ≤ ENNReal.ofReal B * (1 + (r : ℝ≥0∞)))
    (s : ℝ) (t : OrdinarySample) (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    visitForestValue p (farInverse s) t ≤ ENNReal.ofReal B * radiusMoment s t := by
  refine (visitForestValue_farInverse_le_inverseMass p s t ht).trans ?_
  unfold radiusMoment
  split
  · have hr : (Ord.radiusNat t : ℝ≥0∞) = ordinaryRadius t :=
      Ord.radiusNat_spec_of_finite t ht
    simpa only [hr] using hB (Ord.radiusNat t)
  · exact bot_le

/-- Length of the strict tail above s, including the extended radius ∞. -/
private theorem lintegral_radius_excess (s : ℝ) (hs : 0 ≤ s) (R : ℝ≥0∞) :
    (∫⁻ u in Set.Ioi s, {v : ℝ | ENNReal.ofReal v < R}.indicator 1 u) =
      R - ENNReal.ofReal s := by
  have hm : MeasurableSet {v : ℝ | ENNReal.ofReal v < R} :=
    measurableSet_lt measurable_id.ennreal_ofReal measurable_const
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  by_cases hR : R = ⊤
  · subst R
    simp [ENNReal.ofReal_lt_top, Real.volume_Ioi, ENNReal.top_sub]
  have he : {v : ℝ | ENNReal.ofReal v < R} ∩ Set.Ioi s = Set.Ioo s R.toReal := by
    ext u
    exact ⟨fun h ↦ ⟨h.2, (ENNReal.ofReal_lt_iff_lt_toReal (hs.trans h.2.le) hR).mp h.1⟩,
      fun h ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal (hs.trans h.1.le) hR).mpr h.2, h.1⟩⟩
  rw [he, Real.volume_Ioo, ENNReal.ofReal_sub _ hs, ENNReal.ofReal_toReal hR]

/-- The atom at s contributes to the first term. The excess uses the strict
tail, integrated over the open ray by Tonelli (revised paper, line 1099). -/
theorem radiusMoment_tail_identity (p : CriticalOffspring) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ t, radiusMoment s t ∂ordinarySpatialLaw p) =
      (1 + ENNReal.ofReal s) * ordinarySpatialLaw p {t | ENNReal.ofReal s ≤ ordinaryRadius t} +
      ∫⁻ u in Set.Ioi s, ordinarySpatialLaw p {t | ENNReal.ofReal u < ordinaryRadius t}
        ∂MeasureTheory.volume := by
  let _ : IsProbabilityMeasure (ordinarySpatialLaw p) := Ord.instIsProbabilityMeasureLaw p 5
  let E := {t | ENNReal.ofReal s ≤ ordinaryRadius t}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_ordinaryRadius
  let f (t : OrdinarySample) (u : ℝ) : ℝ≥0∞ :=
    {v : ℝ | ENNReal.ofReal v < ordinaryRadius t}.indicator 1 u
  have hf : Measurable (Function.uncurry f) :=
    measurable_one.indicator (measurableSet_lt measurable_snd.ennreal_ofReal
      (measurable_ordinaryRadius.comp measurable_fst))
  have hsplit (t : OrdinarySample) : radiusMoment s t =
      E.indicator (fun _ ↦ 1 + ENNReal.ofReal s) t + ∫⁻ u in Set.Ioi s, f t u := by
    rw [show (∫⁻ u in Set.Ioi s, f t u) = ordinaryRadius t - ENNReal.ofReal s from
      lintegral_radius_excess s hs (ordinaryRadius t)]
    by_cases h : ENNReal.ofReal s ≤ ordinaryRadius t
    · rw [radiusMoment, ite_eq_left h, Set.indicator_of_mem (show t ∈ E from h),
        add_assoc, add_tsub_cancel_of_le h]
    · rw [radiusMoment, ite_eq_right h, Set.indicator_of_notMem (show t ∉ E from h),
        tsub_eq_zero_of_le (le_of_not_ge h), zero_add]
  rw [lintegral_congr hsplit, lintegral_add_left (measurable_const.indicator hE),
    lintegral_indicator_const hE, lintegral_lintegral_swap hf.aemeasurable]
  congr 1
  apply lintegral_congr
  intro u
  exact lintegral_indicator_one (measurableSet_lt measurable_const measurable_ordinaryRadius)

/-- Integrate the local bound on the full-measure set of finite ordinary
trees. This estimate precedes disintegration and also covers threshold zero. -/
private theorem lintegral_farInverse_of_visit_bounds
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      cutFactor p * (∫⁻ t, visitForestValue p (farInverse s) t ∂ordinarySpatialLaw p) ≤
        ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨A, hA, htail⟩ := hRadius
  obtain ⟨B, hB, hmass⟩ := hInv
  have ha : cutFactor p ≠ ⊤ := (ENNReal.div_lt_top starDegree_ne_top
    (pow_ne_zero _ (leaf_probability_pos p).ne')).ne
  have ha₀ : 0 < cutFactor p :=
    ENNReal.div_pos (by norm_num) (ENNReal.pow_ne_top (p.μ.apply_ne_top 0))
  have hpos := ENNReal.toReal_pos ha₀.ne' ha
  have hfinite : ∀ᵐ t ∂ordinarySpatialLaw p, (ordinaryTree t.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  refine ⟨(cutFactor p).toReal * (B * (4 * A)), by positivity, fun s hs ↦ ?_⟩
  calc
    _ ≤ cutFactor p * (∫⁻ t, ENNReal.ofReal B * radiusMoment s t ∂ordinarySpatialLaw p) := by
      refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) bot_le
      exact hfinite.mono fun t ht ↦ visitForestValue_farInverse_le hmass s t ht
    _ ≤ cutFactor p * (ENNReal.ofReal B * ENNReal.ofReal (4 * A / (1+s))) := by
      rw [lintegral_const_mul _ (measurable_radiusMoment s)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (lintegral_radiusMoment_le hA htail hs) bot_le) bot_le
    _ = _ := by
      rw [mul_div_assoc (cutFactor p).toReal, mul_div_assoc B, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ha, ENNReal.ofReal_mul hB.le]

/-- At s = 0 the test counts the entire reciprocal boundary conductance
sum. Its forest integral is finite before conditioning on the observation. -/
theorem forestInverseMoment_of_visit_bounds
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    VisitForestInverseMoment p := by
  obtain ⟨C, _, hbound⟩ := lintegral_farInverse_of_visit_bounds hRadius hInv
  have hzero : farInverse 0 = inverseBoundary := by
    funext t
    simp [farInverse, reaches]
  have h := hbound 0 le_rfl
  rw [hzero] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- The conditional reciprocal cut sum in (far-cuts), averaged over D. -/
theorem lintegral_conditionalFarInverse_le_visits
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, conditionalCutMean K (farInverse s) D ∂Q) ≤
        ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C, hC, hbound⟩ := lintegral_farInverse_of_visit_bounds hRadius hInv
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  rw [lintegral_conditionalCutMean_of_visitCut hCut hDis (measurable_farInverse s)]
  exact hbound s hs

end BRW.Cut

namespace BRW.Five

open Cut

/-- At threshold zero one integrable conditional cut sum bounds every
name. In particular, the two endpoints of every candidate are finite
simultaneously, before taking any real-valued differences. -/
theorem finitePotentials_of_visit_bounds {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    ∀ᵐ D ∂Q, FinitePotentials K D := by
  have hm := forestInverseMoment_of_visit_bounds hRadius hInv
  have hTest : measurableTest inverseBoundary := measurable_cutConductance_code.inv
  filter_upwards [crossingPotential_finite_of_visitMoment hCut hDis hTest hm] with D hD e
  exact ⟨hD _, hD _⟩

/-- Proposition 3.12 in potential form. The conditional far cut sum
majorizes t_s and is used as the truncation height in summation by parts.
The divergence identity is for the actual signed current. -/
theorem outsideEstimate_of_visit_bounds {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hReg : GradientRegularity Q K) (hNorm : RootNormalized Q K)
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    OutsideEstimate Q id (potentialCurrent K) := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hGrad := current_eq_potentialCurrent_of_visits hCut hDis hReg
    (finitePotentials_of_visit_bounds hCut hDis hRadius hInv)
  obtain ⟨C, hC, hbound⟩ := lintegral_conditionalFarInverse_le_visits hCut hDis hRadius hInv
  have hDecay := iInf_farInverse_eq_zero_ae hDis hbound
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have hf := ae_lt_top' (hDis.measurable_mean _ (measurable_farInverse s))
    ((hbound s hs).trans_lt ENNReal.ofReal_lt_top).ne
  apply le_trans (lintegral_mono_ae ?_) (hbound s hs)
  filter_upwards [exteriorGeometry_ae hDis hNorm, hGrad, current_divergence_ae hDis hNorm,
    hDecay, hf] with D hg hc hd hdec hfin
  exact outsideEnergy_le_farInverse hg hc (hd hg) hdec s hfin.ne

/-- The signed-current statement of Proposition 3.12, in particular for
Q = observationLaw p. The strict cutoff is the one in outsideEnergy. -/
theorem outsideEstimate_current_of_visit_bounds {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hReg : GradientRegularity Q K) (hNorm : RootNormalized Q K)
    (hRadius : OrdinaryRadiusTail p) (hInv : ReciprocalVisitsBound p) :
    OutsideEstimate Q id (current K) := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have heq := current_eq_potentialCurrent_of_visits hCut hDis hReg
    (finitePotentials_of_visit_bounds hCut hDis hRadius hInv)
  exact (outsideEstimate_congr Q heq).mpr
    (outsideEstimate_of_visit_bounds hCut hDis hReg hNorm hRadius hInv)

end BRW.Five
