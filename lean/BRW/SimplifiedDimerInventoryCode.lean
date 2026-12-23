module

public import BRW.SimplifiedDimerRepresentatives

@[expose] public section

/-! Finite, countable-valued observations of the actual port table of a
dimer. The random table records the two physical lattice sites of every
distinct incidence and is measurable before any marks are sampled. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A port is determined by its ordered pair of sites. -/
theorem port_ext {a : Site d} {b c : Port a} (h : (b.inside,b.outside)=(c.inside,c.outside)) : b=c := by
  cases b; cases c; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl

/-- Countably many prescribed incidence tables are possible at a fixed dimension. -/
abbrev Table (d : ℕ) [NeZero d] := (a : Site d) × (I : Finset ℕ) × (↥I → Port a)

/-- The sites, finite label set and finite list of ordered bonds determine a countable code. -/
instance tableCountable : Countable (Table d) := by
  let _ (a : Site d) : Countable (Port a) := Function.Injective.countable (f := fun b : Port a ↦ (b.inside,b.outside))
    (fun _ _ h ↦ port_ext h)
  dsimp only [Table]; infer_instance

/-- Discrete measurable structure of the countable port tables. -/
instance tableSpace : MeasurableSpace (Table d) := ⊤

/-- Every collection of incidence tables is measurable. -/
instance tableDiscrete : DiscreteMeasurableSpace (Table d) := ⟨fun _ ↦ trivial⟩

/-- Bond at an external incidence key, or the separate formal second-axis bond at zero. -/
def keyBond (hd : 2≤d) (ω : SpatialSample d) : PortKey → Site d × Site d
  | none => ((formalRootPort hd).inside,(formalRootPort hd).outside)
  | some (u,v) => (position 0 ω.2 u,position 0 ω.2 v)

/-- Both physical endpoints of a fixed incidence key are measurable. -/
theorem measurable_keyBond (hd : 2≤d) (q : PortKey) : Measurable (fun ω : SpatialSample d ↦ keyBond hd ω q) := by
  cases q with
  | none => exact measurable_const
  | some q => exact ((measurable_position 0 q.1).comp measurable_snd).prodMk ((measurable_position 0 q.2).comp measurable_snd)

/-- The port key reads both endpoints of the very same outward incidence. -/
theorem incidence_keyBond (hd : 2≤d) {ω : SpatialSample d} {C} (i : Incidence ω C) :
    keyBond hd ω i.key=((i.port hd).inside,(i.port hd).outside) := by
  cases i with
  | external u v ha hi ho =>
    subst C
    have hn : colonyBase 0 ω (colonyOf 0 ω u) ≠ colonyBase 0 ω (colonyOf 0 ω v) :=
      fun h ↦ ho (Quot.sound ⟨ha,h⟩ : colonyOf 0 ω u=colonyOf 0 ω v).symm
    simp [Incidence.port,Incidence.key,keyBond,portOfBond,hn,id]
  | formal he =>
    subst C
    have cast_sites {a b : Site d} (h : a=b) (e : Port a=Port b) (q : Port a) :
        (q.inside,q.outside)=((cast e q).inside,(cast e q).outside) := by subst b; rfl
    simp only [keyBond,Incidence.key,Incidence.port]
    exact cast_sites (root_base ω).symm _ (formalRootPort hd)

/-- The complete finite physical table agrees with the original random tree at this colony key. -/
def Matches (hd : 2≤d) (ω : SpatialSample d) (r : List ℕ) (T : Table d) : Prop :=
  T.1=base (position 0 ω.2 r) ∧
    (∀ q : PortKey, hasPortKey ω r q ↔ Encodable.encode q∈T.2.1) ∧
    ∀ b : T.2.1, ∃ q : PortKey, Encodable.encode q=b.val ∧
      keyBond hd ω q=((T.2.2 b).inside,(T.2.2 b).outside)

/-- Matching a given table is a measurable event on the Kesten tree. -/
theorem measurableSet_matches (hd : 2≤d) (r : List ℕ) (T : Table d) : MeasurableSet {ω | Matches hd ω r T} := by
  have h1 : MeasurableSet {ω : SpatialSample d | ∀ q, hasPortKey ω r q ↔ Encodable.encode q∈T.2.1} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter; intro q
    by_cases h : Encodable.encode q∈T.2.1
    · simpa only [h,iff_true] using measurableSet_hasPortKey (d := d) r q
    · simp only [h,iff_false]; exact (measurableSet_hasPortKey (d := d) r q).compl
  have h2 : MeasurableSet {ω : SpatialSample d | ∀ b : T.2.1, ∃ q : PortKey, Encodable.encode q=b.val ∧
      keyBond hd ω q=((T.2.2 b).inside,(T.2.2 b).outside)} := by
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    exact .iInter fun b ↦ .iUnion fun q ↦ (MeasurableSet.const _).inter (measurableSet_eq_fun (measurable_keyBond hd q) measurable_const)
  exact (measurableSet_eq_fun measurable_const ((measurable_of_countable base).comp ((measurable_position 0 r).comp measurable_snd))).inter (h1.inter h2)

/-- The prescribed labels and both endpoints uniquely determine the table, without an ordering of its rows. -/
theorem matches_unique {hd : 2≤d} {ω : SpatialSample d} {r : List ℕ} {T U : Table d}
    (h : Matches hd ω r T) (k : Matches hd ω r U) : T=U := by
  obtain ⟨a,I,P⟩ := T
  obtain ⟨b,K,Q⟩ := U
  obtain rfl : a=b := h.1.trans k.1.symm
  have sub {S V : Table d} (hS : Matches hd ω r S) (hV : Matches hd ω r V) : S.2.1 ⊆ V.2.1 := by
    intro i hi
    obtain ⟨q,he,_⟩ := hS.2.2 ⟨i,hi⟩
    change Encodable.encode q=i at he
    rwa [← he,← hV.2.1,hS.2.1,he]
  obtain rfl : I=K := Subset.antisymm (sub h k) (sub k h)
  congr 2
  funext i
  obtain ⟨u,hu,he⟩ := h.2.2 i
  obtain ⟨v,hv,hf⟩ := k.2.2 i
  obtain rfl := Encodable.encode_injective (hu.trans hv.symm)
  exact port_ext (he.symm.trans hf)

/-- Read the finite incidence table. An infinite or absent record can use the empty table without any choice on actual finite colonies. -/
def readTable (hd : 2≤d) (ω : SpatialSample d) (r : List ℕ) : Table d :=
  if h : ∃ T, Matches hd ω r T then h.choose else ⟨0,∅,fun i ↦ (Finset.notMem_empty _ i.property).elim⟩

/-- On any matched inventory the deterministic table reader returns its exact code. -/
theorem readTable_eq {hd : 2≤d} {ω : SpatialSample d} {r} {T : Table d} (h : Matches hd ω r T) :
    readTable hd ω r=T := by
  rw [readTable,dite_eq_left (show ∃ U, Matches hd ω r U from ⟨T,h⟩)]
  exact matches_unique (Classical.choose_spec _) h

/-- Measurability of the entire finite incidence table at every word key. -/
theorem measurable_readTable (hd : 2≤d) (r : List ℕ) : Measurable (fun ω : SpatialSample d ↦ readTable hd ω r) := by
  apply measurable_to_countable'
  intro T
  have hE : MeasurableSet {ω : SpatialSample d | ∃ U, Matches hd ω r U} := by
    simp only [Set.ofPred_exists]; exact .iUnion (measurableSet_matches hd r)
  let empty : Table d := ⟨0,∅,fun i ↦ (Finset.notMem_empty _ i.property).elim⟩
  have he : (fun ω : SpatialSample d ↦ readTable hd ω r) ⁻¹' {T} =
      {ω | Matches hd ω r T} ∪ ({ω | ∃ U, Matches hd ω r U}ᶜ ∩ {ω | empty=T}) := by
    ext ω
    change readTable hd ω r=T ↔ Matches hd ω r T ∨ (¬∃ U, Matches hd ω r U) ∧ empty=T
    by_cases h : ∃ U, Matches hd ω r U
    · obtain ⟨U,hU⟩ := h
      rw [readTable_eq hU]
      exact ⟨fun e ↦ .inl (e ▸ hU),fun v ↦ v.elim (matches_unique hU) (fun a ↦ (a.1 ⟨U,hU⟩).elim)⟩
    · simp [readTable,h,empty,show ¬Matches hd ω r T from fun z ↦ h ⟨T,z⟩]
  rw [he]; exact (measurableSet_matches hd r T).union (hE.compl.inter (MeasurableSet.const _))

/-- For every finite actual colony there is an inventory with these numerical keys and exactly the measured table of physical ports. -/
theorem actual_table (hd : 2≤d) {ω : SpatialSample d} (C : Colony 0 ω) [Finite (Incidence ω C)] :
    ∃ L : Inventory ω C, (∀ i, Encodable.encode (L.incidence i).key=i.val) ∧
      readTable hd ω (colonyKey 0 ω C) = ⟨colonyBase 0 ω C,L.labels,fun i ↦ (L.incidence i).port hd⟩ := by
  let f (i : Incidence ω C) := Encodable.encode i.key
  have hfin := Set.finite_range f
  let I := hfin.toFinset
  let e : Incidence ω C ≃ ↥I := (Equiv.ofInjective f (Encodable.encode_injective.comp Incidence.key_injective)).trans
    (Equiv.subtypeEquivRight fun i ↦ (hfin.mem_toFinset (a := i)).symm)
  let L : Inventory ω C := ⟨I,e.symm⟩
  have hval (i : I) : f (e.symm i)=i.val := congrArg Subtype.val (e.apply_symm_apply i)
  refine ⟨L,hval,readTable_eq ⟨?_,?_,?_⟩⟩
  · induction C using Quot.inductionOn with
    | _ u =>
      obtain ⟨hr,he⟩ := owner_particle 0 ω u.val u.property
      exact (congrArg (colonyBase 0 ω) he).symm
  · intro q
    rw [hasPortKey_iff]
    change (∃ i : Incidence ω C, i.key=q) ↔ Encodable.encode q∈I
    rw [show I=hfin.toFinset from rfl,Set.Finite.mem_toFinset]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨i,congrArg Encodable.encode h⟩,fun ⟨i,h⟩ ↦ ⟨i,Encodable.encode_injective h⟩⟩
  · exact fun i ↦ ⟨(L.incidence i).key,hval i,incidence_keyBond hd _⟩

end BRW.Simplified.Dimer
