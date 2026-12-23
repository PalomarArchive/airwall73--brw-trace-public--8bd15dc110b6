module

public import BRW.RecurrenceObservation

@[expose] public section

/-! Measurability of the public observation on the marked spatial tree.
Finite increasing lists of representative names certify their ranks. The
construction permits repeated names and uses the specified padding when the
set at a site is infinite. -/

noncomputable section

namespace BRW.Recurrence

open LatticeProb MeasureTheory Colonies
open scoped Classical

private theorem measurable_exists' {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : I → Ω → Prop} (h : ∀ i, MeasurableSet {z | P i z}) : MeasurableSet {z | ∃ i, P i z} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem measurable_forall' {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : I → Ω → Prop} (h : ∀ i, MeasurableSet {z | P i z}) : MeasurableSet {z | ∀ i, P i z} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem measurable_imp' {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hp : MeasurableSet {z | P z}) (hq : MeasurableSet {z | Q z}) :
    MeasurableSet {z | P z → Q z} := by
  have he : {z | P z → Q z} = {z | P z}ᶜ ∪ {z | Q z} := by ext z; simp [imp_iff_not_or]
  exact he ▸ hp.compl.union hq

/-- Countably many measurable descriptions of a value, with agreement on
their overlaps and a known value when no description applies. -/
private theorem measurable_on_cover {Ω I Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Countable I] (P : I → Set Ω) (g : I → Ω → Y) (f : Ω → Y) (empty : Y)
    (hm : ∀ i, MeasurableSet (P i)) (hg : ∀ i, Measurable (g i))
    (he : ∀ i z, z ∈ P i → f z = g i z)
    (hn : ∀ z, (¬ ∃ i, z ∈ P i) → f z = empty) : Measurable f := by
  intro s hs
  have hset : f ⁻¹' s = ((⋃ i, P i)ᶜ ∩ (fun _ : Ω ↦ empty) ⁻¹' s) ∪
      ⋃ i, P i ∩ g i ⁻¹' s := by
    ext z
    constructor
    · intro hz
      by_cases h : ∃ i, z ∈ P i
      · obtain ⟨i, hi⟩ := h
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, (congrArg (· ∈ s) (he i z hi)).mp hz⟩)
      · exact Or.inl ⟨fun hU ↦ h (Set.mem_iUnion.mp hU), (congrArg (· ∈ s) (hn z h)).mp hz⟩
    · rintro (⟨he', hz⟩ | h)
      · exact (congrArg (· ∈ s) (hn z (fun hh ↦ he' (Set.mem_iUnion.mpr hh)))).mpr hz
      · obtain ⟨i, hi, hz⟩ := Set.mem_iUnion.mp h
        exact (congrArg (· ∈ s) (he i z hi)).mpr hz
  rw [hset]
  exact (((MeasurableSet.iUnion hm).compl).inter (measurable_const hs)).union
    (MeasurableSet.iUnion (fun i ↦ (hm i).inter (hg i hs)))

variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

abbrev repP (z : MarkedSample d) (w r : List ℕ) : Prop :=
  ∃ hw : w ∈ kestenTree z.1.1,
    selectedAddress z.1 (marking p z) (colonyOf 0 z.1 (marking p z) ⟨w,hw⟩) = r

def addrName (z : MarkedSample d) (r : List ℕ) : Name := z.2.2.2.2 r

omit [NeZero d] in
private theorem measurable_addrName (r : List ℕ) : Measurable (fun z : MarkedSample d ↦ addrName z r) :=
  (measurable_pi_apply r).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private theorem selectedSite (z : MarkedSample d) (C : Colony 0 z.1 (marking p z)) :
    colonySite 0 z.1 (marking p z) C = position 0 z.1.2 (selectedAddress z.1 (marking p z) C) := by
  have he := colonySite_core 0 z.1 (marking p z) (selectedParticle_core z.1 (marking p z) C)
  simpa only [selectedParticle_colony, selectedAddress] using he

private def activeAddr (z : MarkedSample d) (x : Site d) (r : List ℕ) : Prop :=
  repP p z r r ∧ position 0 z.1.2 r = x

private theorem name_mem_iff (z : MarkedSample d) (x : Site d) (a : Name) :
    a ∈ namesAtSite p z x ↔ ∃ r, activeAddr p z x r ∧ addrName z r = a := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨selectedAddress z.1 (marking p z) C, ⟨?_, (selectedSite p z C).symm.trans hC⟩, rfl⟩
    refine ⟨(selectedParticle z.1 (marking p z) C).property, ?_⟩
    exact congrArg (selectedAddress z.1 (marking p z)) (selectedParticle_colony z.1 (marking p z) C)
  · rintro ⟨r, ⟨⟨hr, hsel⟩, hx⟩, rfl⟩
    let C := colonyOf 0 z.1 (marking p z) ⟨r, hr⟩
    refine ⟨C, (selectedSite p z C).trans ((congrArg (position 0 z.1.2) hsel).trans hx), ?_⟩
    exact congrArg (addrName z) hsel

private abbrev NameList := (n : ℕ) × (Fin n → List ℕ)

private def listsNames (z : MarkedSample d) (x : Site d) (l : NameList) : Prop :=
  (∀ i, activeAddr p z x (l.2 i)) ∧ StrictMono (fun i ↦ addrName z (l.2 i)) ∧
    ∀ r, activeAddr p z x r → ∃ i, addrName z r = addrName z (l.2 i)

private theorem finite_of_list {z : MarkedSample d} {x : Site d} {l : NameList}
    (h : listsNames p z x l) : (namesAtSite p z x).Finite := by
  apply (Set.finite_range (fun i ↦ addrName z (l.2 i))).subset
  intro a ha
  obtain ⟨r, hr, rfl⟩ := (name_mem_iff p z x a).mp ha
  obtain ⟨i, he⟩ := h.2.2 r hr
  exact ⟨i, he.symm⟩

private theorem list_of_finite (z : MarkedSample d) (x : Site d) (hf : (namesAtSite p z x).Finite) :
    ∃ l : NameList, listsNames p z x l := by
  let s := hf.toFinset
  let e := s.orderEmbOfFin rfl
  have hex (i : Fin s.card) : ∃ r, activeAddr p z x r ∧ addrName z r = e i :=
    (name_mem_iff p z x _).mp (hf.mem_toFinset.mp (s.orderEmbOfFin_mem rfl i))
  choose r hr he using hex
  refine ⟨⟨s.card,r⟩, hr, ?_, ?_⟩
  · intro i j hij
    change addrName z (r i) < addrName z (r j)
    rw [he,he]
    exact e.strictMono hij
  · intro a ha
    have hm := hf.mem_toFinset.mpr ((name_mem_iff p z x _).mpr ⟨a,ha,rfl⟩)
    let v : s := ⟨addrName z a, hm⟩
    let i := (s.orderIsoOfFin rfl).symm v
    refine ⟨i, ?_⟩
    change addrName z a = addrName z (r i)
    rw [he]
    exact (congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply v)).symm

private def entry (l : NameList) (i : ℕ) (z : MarkedSample d) : Unit ⊕ Name :=
  if hi : i < l.1 then .inr (addrName z (l.2 ⟨i,hi⟩)) else .inl ()

private theorem rank_eq_entry {z : MarkedSample d} {x : Site d} {l : NameList}
    (h : listsNames p z x l) (i : ℕ) : rankedName p z x i = entry l i z := by
  have hf := finite_of_list p h
  let s := hf.toFinset
  let f := fun j ↦ addrName z (l.2 j)
  have hfmem (j) : f j ∈ s :=
    hf.mem_toFinset.mpr ((name_mem_iff p z x _).mpr ⟨_, h.1 j, rfl⟩)
  have hset : s = Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨r,hr,rfl⟩ := (name_mem_iff p z x _).mp (hf.mem_toFinset.mp ha)
      obtain ⟨j,hj⟩ := h.2.2 r hr
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
    · intro ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact hfmem j
  have hcard : s.card = l.1 := by
    rw [hset, Finset.card_image_of_injective _ h.2.1.injective, Finset.card_univ, Fintype.card_fin]
  have he : f = s.orderEmbOfFin hcard := Finset.orderEmbOfFin_unique hcard hfmem h.2.1
  rw [rankedName, dite_eq_left hf]
  by_cases hi : i < l.1
  · have hj : i < s.card := hcard ▸ hi
    rw [dite_eq_left hj, entry, dite_eq_left hi]
    apply congrArg Sum.inr
    change s.orderEmbOfFin rfl ⟨i,hj⟩ = f ⟨i,hi⟩
    rw [he]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  · have hj : ¬ i < s.card := hcard ▸ hi
    rw [dite_eq_right hj, entry, dite_eq_right hi]

variable (hRep : ∀ w r : List ℕ, MeasurableSet {z : MarkedSample d | repP p z w r})

include hRep in
private theorem measurable_list (x : Site d) (l : NameList) :
    MeasurableSet {z : MarkedSample d | listsNames p z x l} := by
  have hact (r : List ℕ) : MeasurableSet {z : MarkedSample d | activeAddr p z x r} :=
    (hRep r r).inter (measurableSet_eq_fun ((measurable_position 0 r).comp
      (measurable_snd.comp measurable_fst)) measurable_const)
  refine (measurable_forall' (fun i ↦ hact (l.2 i))).inter (MeasurableSet.inter ?_ ?_)
  · apply measurable_forall'
    intro i
    apply measurable_forall'
    intro j
    exact measurable_imp' (MeasurableSet.const (i < j)) (measurableSet_lt (measurable_addrName (l.2 i))
      (measurable_addrName (l.2 j)))
  · exact measurable_forall' fun r ↦ measurable_imp' (hact r) (measurable_exists' fun i ↦
      measurableSet_eq_fun (measurable_addrName r) (measurable_addrName (l.2 i)))

include hRep in
private theorem measurable_rank (x : Site d) (i : ℕ) : Measurable (fun z : MarkedSample d ↦ rankedName p z x i) := by
  apply measurable_on_cover (fun l : NameList ↦ {z | listsNames p z x l}) (fun l ↦ entry l i)
    _ (.inl ()) (measurable_list p hRep x)
  · intro l
    change Measurable (fun z : MarkedSample d ↦ if hi : i < l.1 then
      (Sum.inr (addrName z (l.2 ⟨i,hi⟩)) : Unit ⊕ Name) else .inl ())
    by_cases hi : i < l.1
    · simp only [dite_eq_left hi]
      exact measurable_inr.comp (measurable_addrName _)
    · simp only [dite_eq_right hi]
      exact measurable_const
  · exact fun _ _ h ↦ rank_eq_entry p h i
  · intro z hn
    have hf : ¬ (namesAtSite p z x).Finite := fun hf ↦ hn (list_of_finite p z x hf)
    simp [rankedName, hf]

def endQuery (z : MarkedSample d) (w : List ℕ) (q : Site d × ℕ) : Prop :=
  ∃ r, repP p z w r ∧ position 0 z.1.2 r = q.1 ∧ rankedName p z q.1 q.2 = .inr (addrName z r)

theorem endQuery_iff (z : MarkedSample d) (u : Particle z.1.1) (q : Site d × ℕ) :
    endQuery p z u.val q ↔
      colonySite 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) u) = q.1 ∧
      rankedName p z q.1 q.2 = .inr (colonyName p z (colonyOf 0 z.1 (marking p z) u)) := by
  let C := colonyOf 0 z.1 (marking p z) u
  constructor
  · rintro ⟨r, ⟨_, hr⟩, hx, he⟩
    change selectedAddress z.1 (marking p z) C = r at hr
    subst r
    exact ⟨(selectedSite p z C).trans hx, he⟩
  · rintro ⟨hx,he⟩
    exact ⟨_, ⟨u.property,rfl⟩, (selectedSite p z C).symm.trans hx, he⟩

private theorem measurable_name_eq {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Unit ⊕ Name}
    {v : Ω → Name} (hg : Measurable g) (hv : Measurable v) :
    MeasurableSet {z | g z = .inr (v z)} := by
  let f : Unit ⊕ Name → Bool × Name := Sum.elim (fun _ ↦ (false,0)) (fun a ↦ (true,a))
  have hf : Measurable f := measurable_const.sumElim (measurable_const.prodMk measurable_id)
  have hi : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  have he : {z | g z = .inr (v z)} = {z | f (g z) = f (.inr (v z))} :=
    Set.ext fun _ ↦ hi.eq_iff.symm
  exact he ▸ measurableSet_eq_fun (hf.comp hg) (hf.comp (measurable_inr.comp hv))

include hRep in
theorem measurable_endQuery (w : List ℕ) (q : Site d × ℕ) :
    MeasurableSet {z : MarkedSample d | endQuery p z w q} :=
  measurable_exists' fun r ↦ (hRep w r).inter ((measurableSet_eq_fun ((measurable_position 0 r).comp
    (measurable_snd.comp measurable_fst)) measurable_const).inter
    (measurable_name_eq (measurable_rank p hRep q.1 q.2) (measurable_addrName r)))

private theorem measurable_decision {Ω : Type*} [MeasurableSpace Ω] (P : Ω → Prop)
    (hm : MeasurableSet {z | P z}) : Measurable (fun z ↦ decide (P z)) := by
  have he : (fun z ↦ decide (P z)) = (fun z ↦ if z ∈ {z | P z} then true else false) := by
    funext z; by_cases h : P z <;> simp [h]
  rw [he]
  exact Measurable.ite hm measurable_const measurable_const

variable {p} (W : BudWeights p d)

abbrev fixedP (z : MarkedSample d) (w v : List ℕ) : Prop :=
  ∃ e : ColonyTreeBond z.1 (marking p z), e.near.val = w ∧ e.far.val = v ∧ e.nearIncidence ∈ fixedAt W z _

abbrev rootP (z : MarkedSample d) : Prop := Incidence.formalRoot rfl ∈
  fixedAt W z (colonyOf 0 z.1 (marking p z) (root z.1.1))

include hRep in
/-- The only model-specific measurability inputs are on fixed particle
addresses. Sorting names, recording the root, and revealing directed fixed
bonds are all measurable operations on these inputs. -/
theorem measurable_observe_of_addresses
    (hFixed : ∀ w v : List ℕ, MeasurableSet {z : MarkedSample d | fixedP W z w v})
    (hRoot : MeasurableSet {z : MarkedSample d | rootP W z}) :
    Measurable (fun z : MarkedSample d ↦ observe z W) := by
  have hname : Measurable (fun z : MarkedSample d ↦ colonyName p z
      (colonyOf 0 z.1 (marking p z) (root z.1.1))) := by
    apply measurable_on_cover (fun r : List ℕ ↦ {z | repP p z [] r}) (fun r z ↦ addrName z r)
      _ 0 (hRep []) measurable_addrName
    · rintro r z ⟨_,hr⟩
      exact congrArg (addrName z) hr
    · intro z hn
      exact (hn ⟨_, (root z.1.1).property, rfl⟩).elim
  apply (Measurable.of_eval (fun x ↦ Measurable.of_eval (fun i ↦ measurable_rank p hRep x i))).prodMk
  refine (Measurable.of_eval fun q ↦ Measurable.of_eval fun s ↦ ?_).prodMk
    (hname.prodMk (measurable_decision _ hRoot))
  apply measurable_decision
  have he : {z : MarkedSample d | ∃ e : ColonyTreeBond z.1 (marking p z),
      (colonySite 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) e.near) = q.1 ∧ rankedName p z q.1 q.2 =
        .inr (colonyName p z (colonyOf 0 z.1 (marking p z) e.near))) ∧
      (colonySite 0 z.1 (marking p z) (colonyOf 0 z.1 (marking p z) e.far) = s.1 ∧ rankedName p z s.1 s.2 =
        .inr (colonyName p z (colonyOf 0 z.1 (marking p z) e.far))) ∧ e.nearIncidence ∈ fixedAt W z _} =
      {z | ∃ w v, fixedP W z w v ∧ endQuery p z w q ∧ endQuery p z v s} := by
    ext z
    constructor
    · rintro ⟨e,hq,hs,hj⟩
      exact ⟨_,_, ⟨e,rfl,rfl,hj⟩, (endQuery_iff p z e.near q).mpr hq, (endQuery_iff p z e.far s).mpr hs⟩
    · rintro ⟨w,v,⟨e,rfl,rfl,hj⟩,hq,hs⟩
      exact ⟨e, (endQuery_iff p z e.near q).mp hq, (endQuery_iff p z e.far s).mp hs, hj⟩
  rw [he]
  exact measurable_exists' fun w ↦ measurable_exists' fun v ↦
    (hFixed w v).inter ((measurable_endQuery p hRep w q).inter (measurable_endQuery p hRep v s))

end BRW.Recurrence
