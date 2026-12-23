module

public import BRW.SimplifiedDimerCutAddresses

@[expose] public section

/-! Identify the root component of a deleted ranked colony edge by
prefix of the actual entrance particle in the original finite genealogy. -/

noncomputable section
open LatticeProb Finset Set SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- At an actual entry, projecting a descendant to its owner preserves
and reflects the prefix condition for the entire rooted component. -/
theorem entry_prefix_iff (x : Site d) (δ : StepField d) {v : List ℕ} (self : owner x δ v=v) (w : List ℕ) :
    v <+: owner x δ w ↔ v <+: w :=
  ⟨fun h ↦ h.trans (owner_prefix ..),fun ⟨l,h⟩ ↦ h ▸ owner_below_entry x δ self l⟩

/-- The rank at the root has the actual empty particle address. -/
theorem RankedChart.root_key (C : RankedChart hd) (a : C.shape.Assignment hd) : C.particleKey a C.rootRank=[] := by
  have zero (S : BranchShape d) (b : S.Assignment hd) (v : S.Nodes) (h : S.nodeDepth v=0) : S.nodeKey hd b v=[] := by
    cases S with
    | vacant => exact Empty.elim v
    | colony T j J ch => cases v with
      | none => rfl
      | some q => exact False.elim (Nat.succ_ne_zero _ h)
  exact zero C.shape a _ C.root_info.choose_spec.2.1

/-- A child and its parent stay on the same side of a specified entry
word, except for the unique edge entering that exact colony. -/
theorem RankedChart.child_below (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d) (real : X∈C.shape.realEvent hd a)
    (v : Fin C.count) (self : owner 0 X.2 (C.particleKey a v)=C.particleKey a v) {i j} (edge : C.childRow i j) :
    C.particleKey a v <+: C.particleKey a j ↔ C.particleKey a v <+: C.particleKey a i ∨ j=v := by
  obtain ⟨w,k,h,slot⟩ := C.child_slot a X real edge
  have parent : C.particleKey a v <+: C.particleKey a i ↔ C.particleKey a v <+: w := slot.2.1 ▸ entry_prefix_iff 0 X.2 self w
  rw [parent,h]
  constructor
  · intro pre
    by_cases len : (C.particleKey a v).length≤w.length
    · exact .inl (List.prefix_of_prefix_length_le pre (List.prefix_append ..) len)
    · have l := pre.length_le
      simp only [List.length_append,List.length_singleton] at l
      have eq := pre.eq_of_length (by simp; omega)
      exact .inr (C.particleKey_injective a (h.trans eq.symm))
  · rintro (below|rfl)
    · exact below.trans (List.prefix_append ..)
    · exact h ▸ List.prefix_refl _

/-- Removing a true parent-to-child edge leaves precisely the ranks
outside the child's particle prefix connected to the root; all ranks
inside the prefix remain connected to the specified child. -/
theorem RankedChart.particle_cut_components (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) {i j} (edge : C.childRow i j) :
    let G := C.inventory.graph.deleteEdges {s(i,j)}
    ∀ k, (G.Reachable C.rootRank k ↔ ¬C.particleKey a j <+: C.particleKey a k) ∧
      (G.Reachable j k ↔ C.particleKey a j <+: C.particleKey a k) := by
  let G := C.inventory.graph.deleteEdges {s(i,j)}
  let P (k : Fin C.count) := C.particleKey a j <+: C.particleKey a k
  obtain ⟨w,hk,word,slot⟩ := C.child_slot a X real edge
  have self : owner 0 X.2 (C.particleKey a j)=C.particleKey a j := by rw [word,owner_child,ite_eq_right slot.2.2]
  have noRoot : ¬P C.rootRank := by change ¬_ <+: _; rw [C.root_key a,word]; simp
  have yes : P j := List.prefix_refl _
  have preserve {u v} (h : G.Adj u v) : P u ↔ P v := by
    obtain ⟨orig,diff⟩ := deleteEdges_adj.mp h
    have one {x y} (e : C.childRow x y) (ne : s(x,y)≠s(i,j)) : P x ↔ P y := by
      have other : y≠j := by
        rintro rfl
        have eq : x=i := Fin.ext ((C.child_info e).1.symm.trans (C.child_info edge).1)
        exact ne (eq ▸ rfl)
      exact (C.child_below a X real j self e).trans (or_iff_left other) |>.symm
    change C.childRow u v ∨ C.childRow v u at orig
    rcases orig with e|e
    · exact one e (fun eq ↦ diff (Set.mem_singleton_iff.mpr eq))
    · exact (one e (fun eq ↦ diff (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans eq)))).symm
  have path {u v} (p : G.Reachable u v) : P u ↔ P v := by
    rw [reachable_iff_reflTransGen] at p
    induction p with | refl => rfl | tail _ h ih => exact ih.trans (preserve h)
  have cover (k) : (P k → G.Reachable j k) ∧ (¬P k → G.Reachable C.rootRank k) := by
    induction hn : C.generation k using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases r : k=C.rootRank
      · subst k; exact ⟨fun h ↦ (noRoot h).elim,fun _ ↦ .rfl⟩
      by_cases b : k=j
      · subst k; exact ⟨fun _ ↦ .rfl,fun h ↦ (h yes).elim⟩
      obtain ⟨u,e⟩ := C.parent_exists r
      have level := (C.child_info e).2.1
      obtain ⟨far,near⟩ := ih (C.generation u) (by omega) u rfl
      have survive : G.Adj u k := by
        apply deleteEdges_adj.mpr; refine ⟨Or.inl e,?_⟩
        intro same
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp same) with ⟨_,eq⟩|⟨eq₁,eq₂⟩
        · exact b eq
        · have step := (C.child_info edge).2.1; rw [eq₁,eq₂] at level; omega
      exact ⟨fun h ↦ (far ((preserve survive).mpr h)).trans survive.reachable,
        fun h ↦ (near (mt (preserve survive).mp h)).trans survive.reachable⟩
  dsimp only
  intro k
  exact ⟨⟨fun h ↦ mt (path h).mpr noRoot,(cover k).2⟩,⟨fun h ↦ (path h).mp yes,(cover k).1⟩⟩

/-- The formal terminal row at the tip ends at the original vacant child.
Its real parent belongs to exactly the named tip colony. -/
theorem RankedChart.tip_owner (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) :
    owner 0 X.2 (C.shape.gapKey hd a C.gap).dropLast=C.particleKey a C.tipRank := by
  let i := C.tipRank
  let b : ↥((C.shape.tableAt (C.order i)).2.1.erase (C.shape.incomingRow (C.order i))) := ⟨C.count+1,C.tip_info.choose_spec.2.1⟩
  let w := C.shape.exitWord hd a (C.order i) b
  have eq : C.shape.gapKey hd a C.gap=w := by
    rcases C.shape.exit_target_word hd a _ _ _ C.layout (C.order i) b with ⟨u,val,_⟩ | ⟨g,_,word⟩
    · have less := (C.order.symm u).isLt; change (C.order.symm u).val=C.count+1 at val; omega
    · exact C.only_gap g ▸ word
  have hn : w≠[] := C.shape.exitWord_ne_nil hd a _ b
  have append : w.dropLast++[w.getLast hn]=w := List.dropLast_append_getLast hn
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize es : C.shape=S at h ⊢; cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have xy := C.shape.exit_sites hd a C.consistent 0 start X real (C.order i) b
  have slot := (C.shape.outgoing_rows hd a C.normal C.consistent 0 start X real (C.order i) w.dropLast (w.getLast hn)).mpr
    ⟨b,append.symm,congrArg Prod.fst xy,by rw [append]; exact congrArg Prod.snd xy⟩
  rw [eq]; exact slot.2.1

/-- Every native cut points down an actual parent-to-child particle edge,
and its finite root component is precisely the complement of the child's
address prefix among the sorted true colony representatives. -/
theorem RankedChart.native_cut_side (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) (c : NamedCut C.inventory) :
    C.childRow c.near c.far ∧
    C.particleKey a c.far <+: C.particleKey a C.tipRank ∧
    ∀ k, k∈cutIndices c.forest.graph c.forest.root ↔ ¬C.particleKey a c.far <+: C.particleKey a k := by
  have edge : C.childRow c.near c.far := by
    have adj : C.childRow c.near c.far ∨ C.childRow c.far c.near := c.adj
    rcases adj with h|h
    · exact h
    · have root := c.rootNear
      change (C.inventory.graph.deleteEdges {s(c.near,c.far)}).Reachable C.rootRank c.near at root
      rw [Sym2.eq_swap (a := c.near) (b := c.far)] at root
      exact ((C.particle_cut_components a X real h c.near).1.mp root (List.prefix_refl _)).elim
  have parts := C.particle_cut_components a X real edge
  refine ⟨edge,(parts C.tipRank).2.mp c.tipFar.symm,fun k ↦ ?_⟩
  rw [NamedCut.mem_cutIndices]
  change (C.inventory.graph.deleteEdges {s(c.near,c.far)}).Reachable C.rootRank k ↔ _
  exact (parts k).1

/-- On an actual endpoint chart, a downward physical edge is eligible
precisely when the formal terminal parent lies below it and both
incidences are free. Eligibility determines its one directed cut. -/
theorem RankedChart.native_cut_iff (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) (i j : Fin C.count) :
    (∃ c : NamedCut C.inventory, c.near=i ∧ c.far=j) ↔
      C.childRow i j ∧ C.particleKey a j <+: (C.shape.gapKey hd a C.gap).dropLast ∧
        j.val∉(C.inventory.marks i).val ∧ i.val∉(C.inventory.marks j).val := by
  have test (h : C.childRow i j) : C.particleKey a j <+: C.particleKey a C.tipRank ↔
      C.particleKey a j <+: (C.shape.gapKey hd a C.gap).dropLast := by
    obtain ⟨w,k,word,slot⟩ := C.child_slot a X real h
    have self : owner 0 X.2 (C.particleKey a j)=C.particleKey a j := by rw [word,owner_child,ite_eq_right slot.2.2]
    rw [←C.tip_owner a X real]; exact entry_prefix_iff 0 X.2 self _
  constructor
  · rintro ⟨c,rfl,rfl⟩
    obtain ⟨edge,below,_⟩ := C.native_cut_side a X real c
    exact ⟨edge,(test edge).mp below,c.unmarkedNear,c.unmarkedFar⟩
  · rintro ⟨edge,path,near,far⟩
    obtain ⟨w,k,word,slot⟩ := C.child_slot a X real edge
    have short : ¬C.particleKey a j <+: C.particleKey a i := by
      rw [word,←slot.2.1]; intro h
      have le := (h.trans (owner_prefix 0 X.2 w)).length_le; simp at le
    have parts := C.particle_cut_components a X real edge
    exact ⟨⟨i,j,Or.inl edge,(parts i).1.mpr short,((parts C.tipRank).2.mpr ((test edge).mpr path)).symm,near,far⟩,rfl,rfl⟩

/-- The root side of a true finite cut consists exactly of the owners of
the original retained particles outside the far entry's prefix. In
particular its size counts distinct colonies even at repeated visits. -/
theorem RankedChart.endpoint_cut_keys (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (gap : C.shape.gapKey hd a C.gap=b.1.exitWord)
    (real : b.sample δ∈C.shape.realEvent hd a) (cut : NamedCut C.inventory) :
    let v := C.particleKey a cut.far
    let A := cutIndices cut.forest.graph cut.forest.root
    let K := (b.1.parents.filter fun w ↦ ¬v <+: w).image (owner 0 (b.steps δ))
    A.image (C.particleKey a)=K ∧ A.card=K.card := by
  let X := b.sample δ
  let v := C.particleKey a cut.far
  let A := cutIndices cut.forest.graph cut.forest.root
  let K := (b.1.parents.filter fun w ↦ ¬v <+: w).image (owner 0 (b.steps δ))
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have reps := C.shape.endpoint_owners hd C.normal C.consistent start a C.gap C.only_gap δ b gap real
  obtain ⟨edge,_,side⟩ := C.native_cut_side a X real cut
  obtain ⟨u,k,word,slot⟩ := C.child_slot a X real edge
  have self : owner 0 (b.steps δ) v=v := by
    change owner 0 X.2 (C.particleKey a cut.far)=C.particleKey a cut.far
    rw [word,owner_child,ite_eq_right slot.2.2]
  have bij : A.image (C.particleKey a)=K := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have live : C.particleKey a i∈b.realOwners δ := by
        change _∈(b.realOwners δ : Set (List ℕ)); rw [←reps]; exact ⟨C.order i,rfl⟩
      obtain ⟨w,hw,eq⟩ := mem_image.mp live
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,?_⟩,eq⟩
      exact fun below ↦ (side i).mp hi (eq ▸ (entry_prefix_iff 0 (b.steps δ) self w).mpr below)
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      obtain ⟨living,outside⟩ := mem_filter.mp hw
      have live : owner 0 (b.steps δ) w∈b.realOwners δ := mem_image.mpr ⟨w,living,rfl⟩
      have hr : owner 0 (b.steps δ) w∈Set.range (C.shape.nodeKey hd a) := reps.symm ▸ live
      obtain ⟨u,eq⟩ := hr
      have key : C.particleKey a (C.order.symm u)=owner 0 (b.steps δ) w := by simpa only [particleKey,C.order.apply_symm_apply] using eq
      exact mem_image.mpr ⟨_,(side _).mpr (fun below ↦ outside ((entry_prefix_iff 0 (b.steps δ) self w).mp (key ▸ below))),key⟩
  exact ⟨bij,(Finset.card_image_of_injective A (C.particleKey_injective a)).symm.trans (congrArg Finset.card bij)⟩

/-- The entire boundary of a finite root piece, indexed by two actual
colony owners and one oriented lattice bond between their dimers. -/
def EndpointCode.ownerBoundary (b : EndpointCode d) (δ : Dir d) (v : List ℕ) :
    Set (List ℕ × List ℕ × Site d × Site d) :=
  {e | e.1∈b.realOwners δ ∧ e.2.1∈b.realOwners δ ∧ ¬v <+: e.1 ∧ v <+: e.2.1 ∧
    e.2.2∈bonds (base (position 0 (b.steps δ) e.1)) (base (position 0 (b.steps δ) e.2.1))}

/-- Retain both actual particle keys and the physical sites of a
candidate in the ranked residual forest. -/
def RankedChart.candidateKey (C : RankedChart hd) (a : C.shape.Assignment hd)
    (cut : NamedCut C.inventory) (q : cut.forest.Join) : List ℕ × List ℕ × Site d × Site d :=
  (C.particleKey a q.1.val,C.particleKey a q.2.1.val,q.2.2.val)

/-- Repeated occurrences of a dimer or of one lattice bond do not
identify distinct candidates in the original particle coordinates. -/
theorem RankedChart.candidateKey_injective (C : RankedChart hd) (a : C.shape.Assignment hd)
    (cut : NamedCut C.inventory) : Function.Injective (C.candidateKey a cut) := by
  rintro ⟨i,j,e⟩ ⟨k,l,f⟩ h
  have hi : i=k := Subtype.ext (C.particleKey_injective a (congrArg Prod.fst h))
  subst k
  have hj : j=l := Subtype.ext (C.particleKey_injective a (congrArg (fun x ↦ x.2.1) h))
  subst l
  have he : e=f := Subtype.ext (congrArg (fun x ↦ x.2.2) h)
  subst f; rfl

/-- Every lattice candidate of the complete finite endpoint, with
both original owners and its physical bond specified, is attained by
the inventory of the deleted chart. -/
theorem RankedChart.candidateKey_range (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (gap : C.shape.gapKey hd a C.gap=b.1.exitWord)
    (real : b.sample δ∈C.shape.realEvent hd a) (cut : NamedCut C.inventory) :
    Set.range (C.candidateKey a cut)=b.ownerBoundary δ (C.particleKey a cut.far) := by
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have ent : C.shape.allowsEntrance hd 0 (formalRootPort hd).outside := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h
  have reps := C.shape.endpoint_owners hd C.normal C.consistent start a C.gap C.only_gap δ b gap real
  have keys (w) : w∈b.realOwners δ ↔ ∃ i, C.particleKey a i=w := by
    change w∈(b.realOwners δ : Set (List ℕ)) ↔ _
    rw [←reps]
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨C.order.symm u,by simp only [particleKey,C.order.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩; exact ⟨C.order i,rfl⟩
  have cell (i) : (cut.forest.table i).1=base (position 0 (b.steps δ) (C.particleKey a i)) := by
    have h := C.shape.entry_data hd a C.normal C.consistent 0 _ ent _ real (C.order i)
    change (cut.cutTable i).1=_
    rw [cut.cut_base]
    change (C.shape.tableAt (C.order i)).1=_
    exact h.2.2.2.2.symm
  have side := (C.native_cut_side a _ real cut).2.2
  ext e
  constructor
  · rintro ⟨q,rfl⟩
    have inside : C.particleKey a cut.far <+: C.particleKey a q.2.1.val := by
      by_contra h
      exact (mem_sdiff.mp q.2.1.property).2 ((side _).mpr h)
    refine ⟨(keys _).mpr ⟨_,rfl⟩,(keys _).mpr ⟨_,rfl⟩,(side _).mp q.1.property,inside,?_⟩
    change q.2.2.val∈bonds (base (position 0 (b.steps δ) (C.particleKey a q.1.val)))
      (base (position 0 (b.steps δ) (C.particleKey a q.2.1.val)))
    rw [←cell q.1.val,←cell q.2.1.val]; exact q.2.2.property
  · rintro ⟨lo,hi,left,right,phys⟩
    obtain ⟨i,first⟩ := (keys _).mp lo
    obtain ⟨j,second⟩ := (keys _).mp hi
    have left' := (side i).mpr (first.symm ▸ left)
    have right' : j∈Finset.univ\cutIndices cut.forest.graph cut.forest.root :=
      mem_sdiff.mpr ⟨mem_univ _,fun h ↦ (side j).mp h (second.symm ▸ right)⟩
    have bond : e.2.2∈bonds (cut.forest.table i).1 (cut.forest.table j).1 := by
      rw [cell,cell,first,second]; exact phys
    exact ⟨⟨⟨i,left'⟩,⟨j,right'⟩,⟨e.2.2,bond⟩⟩,Prod.ext first (Prod.ext second rfl)⟩

/-- Bijection preserving the actual oriented bond for every finite
cut. Uniform counting over a residual inventory therefore gives each
concrete candidate exactly its native multiplicity. -/
def RankedChart.endpointBoundaryEquiv (C : RankedChart hd) (a : C.shape.Assignment hd)
    (b : EndpointCode d) (δ : Dir d) (gap : C.shape.gapKey hd a C.gap=b.1.exitWord)
    (real : b.sample δ∈C.shape.realEvent hd a) (cut : NamedCut C.inventory) :
    cut.forest.Join ≃ b.ownerBoundary δ (C.particleKey a cut.far) :=
  (Equiv.ofInjective _ (C.candidateKey_injective a cut)).trans
    (Equiv.subtypeEquivRight fun e ↦ Set.ext_iff.mp (C.candidateKey_range a b δ gap real cut) e)

end BRW.Simplified.Dimer
