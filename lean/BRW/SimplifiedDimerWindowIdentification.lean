module

public import BRW.SimplifiedDimerAddressLaw
public import BRW.SimplifiedDimerBoundaryAverage
public import BRW.SimplifiedDimerParticleSides
public import BRW.SimplifiedRealRadius
public import BRW.SimplifiedDimerIncidenceRows

@[expose] public section

/-! The rank-labelled mark table and the addressed spatial window read
the very same complete physical inventory on a native endpoint away from
its terminal vacancy. -/

noncomputable section
open LatticeProb Finset Set MeasureTheory
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

/-- The actual entering edge of a living representative is an incidence
of the filled ordinary genealogy, including the separate root port. -/
theorem filled_incoming (hd : 2≤d) (X : Ord.Sample d) (r : List ℕ) (live : r∈ordinaryTree X.1) (self : owner 0 X.2 r=r) :
    filledPort hd X r (incomingAddress r) (position 0 X.2 r,if r=[] then (formalRootPort hd).outside else position 0 X.2 r.dropLast) := by
  cases r using List.reverseRecOn with
  | nil => exact ⟨rfl,by simp [formalRootPort]⟩
  | append_singleton w k =>
    have hn : w++[k]≠[] := by simp
    have other : owner 0 X.2 w≠w++[k] := by
      intro h; have le := (owner_prefix 0 X.2 w).length_le; rw [h] at le; simp at le
    simp only [incomingAddress,ite_eq_right hn,List.dropLast_concat,filledPort]
    exact ⟨live,Descriptive.Tree.mem_of_append live,.inr ⟨k,rfl⟩,self,other,True.intro⟩

/-- At a living representative, every original external or formal port
is its unique entrance or a genuinely living external child slot.
The ordered physical sites are included in both alternatives. -/
theorem filledPort_cases (hd : 2≤d) (X : Ord.Sample d) (r : List ℕ) (live : r∈ordinaryTree X.1) (self : owner 0 X.2 r=r) (q : PortKey) (xy : Site d × Site d) :
    filledPort hd X r q xy ↔
      (q=incomingAddress r ∧ xy=(position 0 X.2 r,if r=[] then (formalRootPort hd).outside else position 0 X.2 r.dropLast)) ∨
      ∃ w k, outgoingSlot 0 X r w k ∧ q=outgoingAddress (w++[k]) ∧ xy=(position 0 X.2 w,position 0 X.2 (w++[k])) := by
  constructor
  · cases q with
    | none => rintro ⟨rfl,rfl⟩; exact .inl ⟨rfl,by simp [formalRootPort]⟩
    | some e =>
      obtain ⟨w,v⟩ := e
      rintro ⟨hw,hv,adj,key,other,obs⟩
      have diff : base (position 0 X.2 w)≠base (position 0 X.2 v) := fun he ↦ other (((owner_adj_iff X.2 adj).mpr he).symm.trans key)
      rcases adj with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · exact .inr ⟨w,k,⟨hv,key,diff⟩,by simp [outgoingAddress],obs⟩
      · have he : v++[k]=r := by rw [owner_child,ite_eq_right (Ne.symm diff)] at key; exact key
        rw [←he]; exact .inl ⟨by simp [incomingAddress],by simpa using obs⟩
  · rintro (⟨rfl,rfl⟩ | ⟨w,k,⟨child,key,diff⟩,rfl,rfl⟩)
    · exact filled_incoming hd X r live self
    · have other : owner 0 X.2 (w++[k])≠r := fun h ↦ diff ((owner_adj_iff X.2 (Or.inl ⟨k,rfl⟩)).mp (key.trans h.symm))
      simp only [outgoingAddress,List.dropLast_concat,filledPort]
      exact ⟨Descriptive.Tree.mem_of_append child,child,.inl ⟨k,rfl⟩,key,other,True.intro⟩

/-- On an actual realized endpoint chart, every ranked row is exactly
one addressed external incidence, with the same ordered physical bond. -/
theorem RankedChart.filled_rows {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (X : Ord.Sample d) (real : X∈C.shape.realEvent hd a) (u : C.shape.Nodes) (q : PortKey) (xy : Site d × Site d) :
    let T := C.shape.tableAt u
    filledPort hd X (C.shape.nodeKey hd a u) q xy ↔ ∃ i : T.2.1, C.shape.incidenceAddress hd a [] u i=q ∧
      xy=((tablePort hd T i).inside,(tablePort hd T i).outside) := by
  let S := C.shape
  let r := S.nodeKey hd a u
  let T := S.tableAt u
  let j : T.2.1 := ⟨S.incomingRow u,S.incoming_mem u⟩
  have ent : S.allowsEntrance hd 0 (formalRootPort hd).outside := by
    have e := C.entered; change S.enteredAt hd _ _ at e
    cases h : S with
    | vacant => trivial
    | colony _ _ _ _ => simpa only [h,BranchShape.enteredAt,BranchShape.allowsEntrance] using e
  have start : S.startsAt hd 0 := by
    have h := C.entered; generalize es : C.shape=V at h; change C.shape.startsAt hd 0; rw [es]; cases V with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  obtain ⟨live,self,here,there,_⟩ := S.entry_data hd a C.normal C.consistent 0 (formalRootPort hd).outside ent X real u
  have enter : S.incidenceAddress hd a [] u j=incomingAddress r := S.address_incoming hd a [] u
  have enterSites : ((tablePort hd T j).inside,(tablePort hd T j).outside)=(position 0 X.2 r,if r=[] then (formalRootPort hd).outside else position 0 X.2 r.dropLast) := Prod.ext here there
  dsimp only
  rw [filledPort_cases hd X r live self q xy]
  constructor
  · rintro (⟨rfl,eq⟩ | ⟨w,k,slot,rfl,eq⟩)
    · exact ⟨j,enter,eq.trans enterSites.symm⟩
    · obtain ⟨i,word,hx,hy⟩ := (S.outgoing_rows hd a C.normal C.consistent 0 start X real u w k).mp slot
      exact ⟨⟨i.val,mem_of_mem_erase i.property⟩,(S.address_outgoing hd a [] u i).trans (congrArg outgoingAddress word),eq.trans (Prod.ext hx hy)⟩
  · rintro ⟨i,rfl,rfl⟩
    by_cases h : i=j
    · subst i; exact .inl ⟨enter,enterSites⟩
    · let b : ↥(T.2.1.erase (S.incomingRow u)) := ⟨i.val,mem_erase.mpr ⟨fun eq ↦ h (Subtype.ext eq),i.property⟩⟩
      let w := S.exitWord hd a u b
      have hn : w≠[] := S.exitWord_ne_nil hd a u b
      let k := w.getLast hn
      have eq : w.dropLast++[k]=w := List.dropLast_append_getLast hn
      have site := S.exit_sites hd a C.consistent 0 start X real u b
      have before : position 0 X.2 w.dropLast=(tablePort hd T i).inside := congrArg Prod.fst site
      have after : position 0 X.2 (w.dropLast++[k])=(tablePort hd T i).outside := eq.symm ▸ congrArg Prod.snd site
      refine .inr ⟨w.dropLast,k,(S.outgoing_rows hd a C.normal C.consistent 0 start X real u _ _).mpr ⟨b,eq.symm,before,after⟩,
        (S.address_outgoing hd a [] u b).trans (congrArg outgoingAddress eq.symm),(Prod.ext before after).symm⟩

/-- All rank-labelled ports of a native endpoint colony reappear in its
actual finite spatial window, including the physical bond of each row.
The fixed box contains the dimer and all its neighbours and excludes the
unsampled exit particle. -/
theorem RankedChart.window_table_eq {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (c : EndpointCode d) (s : Dir d) (real : c.sample s∈C.shape.realEvent hd a) (u : C.shape.Nodes) (B : Finset (Site d))
    (halo : withNeighbours (sites (C.shape.tableAt u).1)⊆B) (away : position 0 (c.steps s) c.1.exitWord∉B) :
    let T := C.shape.tableAt u
    let r := C.shape.nodeKey hd a u
    let e := C.shape.addressPermutation hd a [] u
    windowTable hd (finiteWindow B (c.record s)) T.1 r=renameTable T e := by
  let S := C.shape
  let T := S.tableAt u
  let r := S.nodeKey hd a u
  let e := S.addressPermutation hd a [] u
  let W := finiteWindow B (c.record s)
  have ent : S.allowsEntrance hd 0 (formalRootPort hd).outside := by
    have e := C.entered; change S.enteredAt hd _ _ at e
    cases h : S with
    | vacant => trivial
    | colony _ _ _ _ => simpa only [h,BranchShape.enteredAt,BranchShape.allowsEntrance] using e
  have cell := (S.entry_data hd a C.normal C.consistent 0 _ ent _ real u).2.2.2.2
  have port (q xy) := (c.windowPort_iff s hd B r T.1 cell halo away q xy).trans (C.filled_rows a _ real u q xy)
  have keys (i : T.2.1) : e i=Encodable.encode (S.incidenceAddress hd a [] u i) := portPermutation_apply ..
  have matchRows : windowMatches hd W T.1 r (renameTable T e) := by
    refine ⟨rfl,fun q ↦ ?_,fun b ↦ ?_⟩
    · constructor
      · rintro ⟨xy,h⟩; obtain ⟨i,eq,_⟩ := (port q xy).mp h
        exact mem_map.mpr ⟨i.val,i.property,(keys i).trans (congrArg Encodable.encode eq)⟩
      · intro hm; obtain ⟨i,hi,eq⟩ := mem_map.mp hm
        let k : T.2.1 := ⟨i,hi⟩
        exact ⟨_,(port _ _).mpr ⟨k,Encodable.encode_injective ((keys k).symm.trans eq),rfl⟩⟩
    · obtain ⟨i,hi,eq⟩ := mem_map.mp b.property
      let k : T.2.1 := ⟨i,hi⟩
      have back : e.symm b=i := by rw [←eq]; exact e.symm_apply_apply _
      refine ⟨S.incidenceAddress hd a [] u k,(keys k).symm.trans eq,(port _ _).mpr ⟨k,rfl,?_⟩⟩
      have ident : (⟨e.symm b,by simpa only [back] using hi⟩ : T.2.1)=k := Subtype.ext back
      change ((T.2.2 ⟨e.symm b,_⟩).inside,(T.2.2 ⟨e.symm b,_⟩).outside)=_
      rw [ident]
      change ((T.2.2 k).inside,(T.2.2 k).outside)=((tablePort hd T k).inside,(tablePort hd T k).outside)
      simp only [tablePort,dite_eq_left k.property]
  dsimp only
  unfold windowTable
  rw [dite_eq_left (show ∃ A, windowMatches hd W T.1 r A from ⟨_,matchRows⟩)]
  exact windowMatches_unique (Exists.choose_spec _) matchRows

/-- For a fixed realized finite genealogy, the jointly permuted marks at
every colony whose halo is visible have exactly the law of the original
finite spatial reader. The names used to rank the chart can be fixed
before this comparison of the conditional marking fields. -/
theorem RankedChart.window_mark_law {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (p : CriticalOffspring) (c : EndpointCode d) (s : Dir d) (real : c.sample s∈C.shape.realEvent hd a)
    (B : Finset (Site d)) (away : position 0 (c.steps s) c.1.exitWord∉B) :
    let V := {u : C.shape.Nodes // withNeighbours (sites (C.shape.tableAt u).1)⊆B}
    let r := C.shape.nodeKey hd a
    let e := C.shape.addressPermutation hd a []
    (seedLaw p hd).map (fun U (u : V) ↦ (e u.val).finsetCongr (U (r u.val,C.shape.tableAt u.val)))=
      (seedLaw p hd).map (fun U (u : V) ↦ windowMarks hd (C.shape.tableAt u.val).1 (r u.val) (finiteWindow B (c.record s)) U) := by
  let V := {u : C.shape.Nodes // withNeighbours (sites (C.shape.tableAt u).1)⊆B}
  let r := C.shape.nodeKey hd a
  let e := C.shape.addressPermutation hd a []
  let f (U : (List ℕ × Table d) → Finset ℕ) (i) := (e i).finsetCongr (U (r i,C.shape.tableAt i))
  let g (U : (List ℕ × Table d) → Finset ℕ) (i) := U (r i,renameTable (C.shape.tableAt i) (e i))
  let proj (U : C.shape.Nodes → Finset ℕ) (v : V) := U v.val
  have mf : Measurable f := Measurable.of_eval fun i ↦ (measurable_of_countable (e i).finsetCongr).comp (measurable_pi_apply _)
  have mg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mp : Measurable proj := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have eq := congrArg (Measure.map proj) (C.shape.addressed_mark_law p hd a)
  change ((seedLaw p hd).map f).map proj=((seedLaw p hd).map g).map proj at eq
  rw [Measure.map_map mp mf,Measure.map_map mp mg] at eq
  refine eq.trans (congrArg (fun h ↦ (seedLaw p hd).map h) ?_)
  funext U u
  change U (r u.val,renameTable (C.shape.tableAt u.val) (e u.val))=U (r u.val,windowTable hd (finiteWindow B (c.record s)) _ _)
  rw [C.window_table_eq a c s real u.val B u.property away]

/-- For every fixed spatial cutoff the formal vacancy lies outside the
box almost surely for all sufficiently large real annuli. The conclusion
recovers an actual endpoint code under the original annular law. -/
theorem annular_vacancy_outside (p : CriticalOffspring) (hd : 2≤d) (B : Finset (Site d)) :
    let s := formalExitDir hd
    ∀ᶠ R : ℝ in Filter.atTop, ∀ᵐ Y ∂realSpineLaw p R, ∃ c : EndpointCode d,
      Y=c.record s ∧ position 0 (c.steps s) c.1.exitWord∉B := by
  let s := formalExitDir hd
  let D := ∑ x ∈ B, dist (0 : Site d) (x-dirVec s)
  have nonneg : 0≤D := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  dsimp only
  filter_upwards [Filter.eventually_ge_atTop D] with R bound
  unfold realSpineLaw; apply Measure.ae_smul_measure
  unfold cloud; rw [ae_finsetSum_measure_iff]
  intro z hz
  filter_upwards [endpoint_code_ae p z s] with Y hc
  obtain ⟨c,⟨eq,_,pos⟩,_⟩ := hc
  refine ⟨c,eq,?_⟩
  have he := List.dropLast_append_getLast c.1.exit_nonempty
  have endpos : position 0 (c.steps s) c.1.exitWord=z+dirVec s := by
    calc
      _ = position 0 (c.steps s) (c.1.exitWord.dropLast++[c.1.exitWord.getLast c.1.exit_nonempty]) := congrArg _ he.symm
      _ = _ := by rw [position_child,he,c.exit_step,pos]
  rw [endpos]
  intro mem
  have le : dist (0 : Site d) ((z+dirVec s)-dirVec s)≤D :=
    Finset.single_le_sum (fun (x : Site d) (_ : x∈B) ↦ dist_nonneg (x := (0:Site d)) (y := x-dirVec s)) mem
  rw [add_sub_cancel_right] at le
  exact (mem_sdiff.mp hz).2 ((mem_latticeCube_iff_dist_le _ _ (nonneg.trans bound)).mpr (le.trans bound))

/-- Distinct actual colony representatives on the root side of an
endpoint particle cut, with the vacant child excluded. -/
def EndpointCode.rootOwnerKeys (b : EndpointCode d) (δ : Dir d) (v : List ℕ) :=
  (b.1.parents.filter fun w ↦ ¬v <+: w).image (owner 0 (b.steps δ))

/-- Every site of every root-side dimer lies in the prescribed fixed
box as soon as its number of distinct colonies is at most t. -/
theorem EndpointCode.rootOwner_box (b : EndpointCode d) (δ : Dir d) (v : List ℕ) (t : ℕ)
    (bound : (b.rootOwnerKeys δ v).card≤t) (w : List ℕ) (actual : w∈b.1.parents) (side : ¬v <+: w)
    (y : Site d) (cell : base y=base (position 0 (b.steps δ) w)) : y∈latticeCube 0 (2*(t:ℝ)) := by
  have sub : chainKeys 0 (b.steps δ) w⊆b.rootOwnerKeys δ v := by
    intro r hr; obtain ⟨u,pre,rfl⟩ := chainKeys_prefix _ _ _ _ hr
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨b.real_prefix actual pre,fun h ↦ side (h.trans pre)⟩,rfl⟩
  have count : (chainKeys 0 (b.steps δ) w).card≤t := (Finset.card_le_card sub).trans bound
  have dist := chainKeys_dist 0 (b.steps δ) w y cell
  have num : ((chainKeys 0 (b.steps δ) w).card:ℝ)≤t := by exact_mod_cast count
  exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by linarith)

/-- In the finite original endpoint the measurable spatial size test
is equivalent to counting its genuine distinct root-side colonies. -/
theorem EndpointCode.window_size_iff (b : EndpointCode d) (δ : Dir d) (v : List ℕ) (t : ℕ) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowCutSize Q v t (finiteWindow (cutWindow Q) (b.record δ)) ↔ (b.rootOwnerKeys δ v).card≤t := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := finiteWindow (cutWindow Q) (b.record δ)
  have vis {x : Site d} (h : x∈Q) := dimer_visible Q (mem_union_left _ h : x∈withNeighbours Q)
  have closed (h : ∀ w x, ¬v <+: w → windowSite W w=some x → x∈Q) (w : List ℕ) (hw : w∈b.1.parents) (hs : ¬v <+: w) : position 0 (b.steps δ) w∈Q := by
    induction w using List.reverseRecOn with
    | nil => exact (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr (by simp)
    | append_singleton u k ih =>
      have old := ih (b.real_prefix hw (List.prefix_append ..)) (fun p ↦ hs (p.trans (List.prefix_append ..)))
      have neighbour := (endpoints_mem_withNeighbours Q (position_child_adj 0 (b.steps δ) u k) (.inl old)).2
      exact h _ _ hs ((b.windowSite_iff ..).mpr ⟨hw,rfl,mem_union_left _ neighbour⟩)
  dsimp only
  constructor
  · rintro ⟨hq,K,hK,hk⟩
    apply le_trans _ hK; apply Finset.card_le_card
    intro r hr; obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    obtain ⟨live,side⟩ := mem_filter.mp hw
    have inQ := closed hq w live side
    have row := hk w _ side ((b.windowSite_iff ..).mpr ⟨live,rfl,vis inQ (mem_sites_base _)⟩)
    rwa [b.windowOwner_eq _ _ _ live (vis inQ)] at row
  · intro bound
    refine ⟨?_,b.rootOwnerKeys δ v,bound,?_⟩
    · intro w x side row; obtain ⟨live,rfl,_⟩ := (b.windowSite_iff ..).mp row
      exact b.rootOwner_box δ v t bound w live side _ rfl
    · intro w x side row; obtain ⟨live,rfl,_⟩ := (b.windowSite_iff ..).mp row
      have inQ := b.rootOwner_box δ v t bound w live side _ rfl
      rw [b.windowOwner_eq _ _ _ live (vis inQ)]
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨live,side⟩,rfl⟩

/-- The actual root marks, candidate sites and cutoff share the same
root-side set of names under the original endpoint's one name draw. -/
theorem EndpointCode.window_root_names (b : EndpointCode d) (δ : Dir d) (v : List ℕ) (t : ℕ)
    (bound : (b.rootOwnerKeys δ v).card≤t) (f : List ℕ → Name) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowRootNames Q (finiteWindow (cutWindow Q) (b.record δ)) f v=f '' (b.rootOwnerKeys δ v : Set (List ℕ)) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  have vis {x : Site d} (h : x∈Q) := dimer_visible Q (mem_union_left _ h : x∈withNeighbours Q)
  ext x
  constructor
  · rintro ⟨w,y,side,row,inQ,name⟩
    obtain ⟨live,rfl,_⟩ := (b.windowSite_iff ..).mp row
    rw [b.windowOwner_eq _ _ _ live (vis inQ)] at name
    exact ⟨_,mem_image.mpr ⟨w,mem_filter.mpr ⟨live,side⟩,rfl⟩,name⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    obtain ⟨live,side⟩ := mem_filter.mp hw
    have inQ := b.rootOwner_box δ v t bound w live side _ rfl
    exact ⟨w,_,side,(b.windowSite_iff ..).mpr ⟨live,rfl,vis inQ (mem_sites_base _)⟩,inQ,congrArg f (b.windowOwner_eq _ _ _ live (vis inQ))⟩

/-- The finite spatial window at bounded root size recovers the
entire addressed physical boundary of the original endpoint. -/
theorem EndpointCode.window_boundary_keys (b : EndpointCode d) (δ : Dir d) (v : List ℕ)
    (entry : owner 0 (b.steps δ) v=v) (t : ℕ) (bound : (b.rootOwnerKeys δ v).card≤t) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    boundaryKeys Q (finiteWindow (cutWindow Q) (b.record δ)) v=b.ownerBoundary δ v := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let step := b.steps δ
  have visible (x y : Site d) (e : Site d × Site d) (hx : x∈Q) (he : e.1∈Q) (bond : e∈bonds (base x) (base y)) :
      sites (base x)⊆cutWindow Q ∧ sites (base y)⊆cutWindow Q := by
    have fields := physicalBond_fields bond
    have vis := (endpoints_mem_withNeighbours Q fields.2.2 (.inl he)).2
    exact ⟨dimer_visible Q (mem_union_left _ hx),((base_eq_iff ..).mpr fields.2.1) ▸ dimer_visible Q vis⟩
  ext e
  constructor
  · rintro ⟨w,u,x,y,near,far,wx,uy,xq,eq,bond,key₁,key₂⟩
    obtain ⟨hw,rfl,_⟩ := (b.windowSite_iff ..).mp wx
    obtain ⟨hu,rfl,_⟩ := (b.windowSite_iff ..).mp uy
    have vis := visible _ _ _ xq eq bond
    rw [b.windowOwner_eq _ _ _ hw vis.1] at key₁
    rw [b.windowOwner_eq _ _ _ hu vis.2] at key₂
    refine ⟨mem_image.mpr ⟨w,hw,key₁⟩,mem_image.mpr ⟨u,hu,key₂⟩,?_,?_,?_⟩
    · rw [←key₁]; exact fun h ↦ near ((entry_prefix_iff 0 step entry w).mp h)
    · rw [←key₂]; exact (entry_prefix_iff 0 step entry u).mpr far
    · rw [←key₁,←key₂,owner_base,owner_base]; exact bond
  · rintro ⟨first,second,near,far,bond⟩
    obtain ⟨w,hw,key₁⟩ := mem_image.mp first
    obtain ⟨u,hu,key₂⟩ := mem_image.mp second
    have nw : ¬v <+: w := fun h ↦ near (key₁ ▸ (entry_prefix_iff 0 step entry w).mpr h)
    have fu : v <+: u := (entry_prefix_iff 0 step entry u).mp (key₂.symm ▸ far)
    rw [←key₁,←key₂,owner_base,owner_base] at bond
    have box := b.rootOwner_box δ v t bound w hw nw
    have xq := box _ rfl
    have eq := box _ ((base_eq_iff ..).mpr (physicalBond_fields bond).1)
    have vis := visible _ _ _ xq eq bond
    exact ⟨w,u,_,_,nw,fu,(b.windowSite_iff ..).mpr ⟨hw,rfl,vis.1 (mem_sites_base _)⟩,
      (b.windowSite_iff ..).mpr ⟨hu,rfl,vis.2 (mem_sites_base _)⟩,xq,eq,bond,
      (b.windowOwner_eq _ _ _ hw vis.1).trans key₁,(b.windowOwner_eq _ _ _ hu vis.2).trans key₂⟩

/-- The finite uniform boundary choices of the ranked forest correspond
one for one to the actual spatial reader's candidate keys on every
eligible cut. In particular both readers use the same denominator. -/
def RankedChart.windowBoundaryEquiv {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (gap : C.shape.gapKey hd a C.gap=b.1.exitWord)
    (real : b.sample δ∈C.shape.realEvent hd a) (cut : NamedCut C.inventory)
    (t : ℕ) (bound : (cutIndices cut.forest.graph cut.forest.root).card≤t) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    cut.forest.Join ≃ boundaryKeys Q (finiteWindow (cutWindow Q) (b.record δ)) (C.particleKey a cut.far) := by
  have self : owner 0 (b.steps δ) (C.particleKey a cut.far)=C.particleKey a cut.far := by
    obtain ⟨edge,_,_⟩ := C.native_cut_side a _ real cut
    obtain ⟨u,k,key,slot⟩ := C.child_slot a _ real edge
    have different : base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) (u++[k])) := slot.2.2
    rw [key,owner_child,ite_eq_right different]
  have hc : (b.rootOwnerKeys δ (C.particleKey a cut.far)).card≤t := (C.endpoint_cut_keys a b δ gap real cut).2 ▸ bound
  exact (C.endpointBoundaryEquiv a b δ gap real cut).trans
    (Equiv.subtypeEquivRight fun e ↦ (Set.ext_iff.mp (b.window_boundary_keys δ _ self t hc) e).symm)

/-- In one addressed marking of the original endpoint, every visible
row has its recorded mark if and only if its neighbour rank is marked
in the complete chart. The equivalence is simultaneous for any row
of this chart, even when two physical bonds have the same sites. -/
theorem RankedChart.window_row_mark {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (real : b.sample δ∈C.shape.realEvent hd a)
    (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a)
    (B : Finset (Site d)) (away : position 0 (b.steps δ) b.1.exitWord∉B) (u : C.shape.Nodes)
    (visible : withNeighbours (sites (C.shape.tableAt u).1)⊆B) (i : (C.shape.tableAt u).2.1) :
    Encodable.encode (C.shape.incidenceAddress hd a [] u i)∈
      windowMarks hd (C.shape.tableAt u).1 (C.shape.nodeKey hd a u) (finiteWindow B (b.record δ)) U ↔ i.val∈C.shape.marksAt u := by
  let e := C.shape.addressPermutation hd a [] u
  have eq : e i=Encodable.encode (C.shape.incidenceAddress hd a [] u i) := portPermutation_apply ..
  unfold windowMarks
  rw [C.window_table_eq a b δ real u B visible away,marks u,←eq]
  change e i∈(C.shape.marksAt u).map e.toEmbedding ↔ _
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]

/-- For every bounded-size cut of the full finite endpoint, the
window resamples each physical candidate with precisely the uniform
weight prescribed by the ranked residual forest. This per-cut identity
allows any nonnegative score on the two owner keys and the bond. -/
theorem RankedChart.window_boundary_average {hd : 2≤d} (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (gap : C.shape.gapKey hd a C.gap=b.1.exitWord)
    (real : b.sample δ∈C.shape.realEvent hd a) (cut : NamedCut C.inventory)
    (t : ℕ) (bound : (cutIndices cut.forest.graph cut.forest.root).card≤t) (g : BoundaryKey d → ℝ≥0∞) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    keyedBoundaryAverage Q (finiteWindow (cutWindow Q) (b.record δ)) (C.particleKey a cut.far) g=
      (Fintype.card cut.forest.Join : ℝ≥0∞)⁻¹ * ∑ q : cut.forest.Join, g (C.candidateKey a cut q) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := finiteWindow (cutWindow Q) (b.record δ)
  let v := C.particleKey a cut.far
  let A := boundaryKeys Q W v
  let e := C.windowBoundaryEquiv a b δ gap real cut t bound
  have sums (h : BoundaryKey d → ℝ≥0∞) : keyedBoundarySum Q W v h=∑ q : cut.forest.Join, h (C.candidateKey a cut q) := by
    have reindex : (∑' q : cut.forest.Join, h (C.candidateKey a cut q))=∑' k : A, h k.val :=
      e.tsum_eq (fun k : A ↦ h k.val)
    change (∑' k, if k∈A then h k else 0)=_
    simpa only [Set.indicator_apply,tsum_fintype] using (tsum_subtype A h).symm.trans reindex.symm
  have one : keyedBoundarySum Q W v (fun _ ↦ 1)=(Fintype.card cut.forest.Join : ℝ≥0∞) := by
    simpa using sums (fun _ ↦ 1)
  change keyedBoundaryAverage Q W v g=_
  rw [keyedBoundaryAverage,one,sums]

end BRW.Simplified.Dimer
