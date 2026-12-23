module

public import BRW.SimplifiedDimerWindowIdentification
public import BRW.SimplifiedDimerWindowIntegral

@[expose] public section

/-! Read each real parent-to-child incidence of an endpoint chart, with its two mark bits, in the original spatial window. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

omit [NeZero d] in
/-- The last real spine particle of the finite endpoint belongs to its retained prefix. -/
theorem EndpointCode.exit_parent_mem (b : EndpointCode d) : b.1.exitWord.dropLast∈b.1.parents := by
  apply (b.1.rootSide _).mpr
  have eq := List.dropLast_append_getLast b.1.exit_nonempty
  exact ⟨Descriptive.Tree.mem_of_append (eq.symm ▸ b.1.legal),fun pre ↦ by
    have h := pre.length_le
    have pos := List.length_pos_iff.mpr b.1.exit_nonempty
    rw [List.length_dropLast] at h; omega⟩

omit [NeZero d] in
/-- A true spine bit in an endpoint window singles out exactly the retained
prefix through the parent of the vacancy. -/
theorem EndpointCode.windowSpine_iff (b : EndpointCode d) (δ : Dir d) (B : Finset (Site d)) (w : List ℕ) (x : Site d) :
    finiteWindow B (b.record δ) w=.inr (x,true) ↔
      w∈b.1.parents ∧ w <+: b.1.exitWord.dropLast ∧ position 0 (b.steps δ) w=x ∧ x∈B := by
  constructor
  · intro row
    have site : windowSite (finiteWindow B (b.record δ)) w=some x := by simp [windowSite,row]
    obtain ⟨hw,pos,box⟩ := (b.windowSite_iff ..).mp site
    have pre : w <+: b.1.exitWord := finiteWindow_flag_prefix B _ w x row
    have ne : w≠b.1.exitWord := fun e ↦ ((b.1.rootSide w).mp hw).2 (e ▸ List.prefix_refl _)
    have lt := lt_of_le_of_ne pre.length_le (fun e ↦ ne (pre.eq_of_length e))
    exact ⟨hw,List.prefix_of_prefix_length_le pre b.1.exitWord.dropLast_prefix (by simp; omega),pos,box⟩
  · rintro ⟨hw,pre,rfl,vis⟩
    have out := ((b.1.rootSide w).mp hw).2
    have flag := List.prefix_iff_eq_take.mp (pre.trans b.1.exitWord.dropLast_prefix)
    simp [finiteWindow,EndpointCode.record,out,hw,entry,vis,flag.symm]

/-- The table of a rank is based at the dimer of its actual representative particle. -/
theorem RankedChart.rank_cell (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) (i : Fin C.count) :
    base (position 0 X.2 (C.particleKey a i))=(C.rows i).1 := by
  have ent : C.shape.allowsEntrance hd 0 (formalRootPort hd).outside := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h
  exact (C.shape.entry_data hd a C.normal C.consistent 0 _ ent _ real (C.order i)).2.2.2.2

/-- Every retained owner in the actual endpoint has exactly one rank. -/
theorem RankedChart.rank_keys (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a) (w : List ℕ) :
    w∈b.realOwners δ ↔ ∃ i, C.particleKey a i=w := by
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  change w∈(b.realOwners δ : Set (List ℕ)) ↔ _
  rw [←C.shape.endpoint_owners hd C.normal C.consistent start a C.gap C.only_gap δ b gap real]
  exact ⟨fun ⟨u,h⟩ ↦ ⟨C.order.symm u,by simpa only [particleKey,C.order.apply_symm_apply] using h⟩,
    fun ⟨i,h⟩ ↦ ⟨C.order i,h⟩⟩

/-- The two original mark tests at an actual crossing are exactly the
two rank-labelled incidences. The window can contain arbitrary additional data. -/
theorem RankedChart.window_edge_marks (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (real : b.sample δ∈C.shape.realEvent hd a) (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a)
    (B : Finset (Site d)) (away : position 0 (b.steps δ) b.1.exitWord∉B)
    {i j : Fin C.count} (edge : C.childRow i j) (u : List ℕ) (k : ℕ)
    (key : C.particleKey a j=u++[k]) (par : owner 0 (b.steps δ) u=C.particleKey a i)
    (live : u++[k]∈b.1.parents) (cross : base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) (u++[k])))
    (hi : withNeighbours (sites (base (position 0 (b.steps δ) u)))⊆B)
    (hj : withNeighbours (sites (base (position 0 (b.steps δ) (u++[k]))))⊆B) :
    let W := finiteWindow B (b.record δ)
    let x := base (position 0 (b.steps δ) u)
    let y := base (position 0 (b.steps δ) (u++[k]))
    (Encodable.encode (some (u,u++[k]) : PortKey)∈windowMarks hd x (windowOwner W u) W U ↔ j.val∈(C.inventory.marks i).val) ∧
    (Encodable.encode (some (u++[k],u) : PortKey)∈windowMarks hd y (windowOwner W (u++[k])) W U ↔ i.val∈(C.inventory.marks j).val) := by
  let v := u++[k]
  have src : base (position 0 (b.steps δ) u)=(C.rows i).1 := by
    rw [←owner_base 0 (b.steps δ) u,par]; exact C.rank_cell a _ real i
  have dst : base (position 0 (b.steps δ) v)=(C.rows j).1 := by change base (position 0 (b.steps δ) (u++[k]))=_; rw [←key]; exact C.rank_cell a _ real j
  have oi := b.windowOwner_eq δ B u (b.real_prefix live (List.prefix_append ..)) (fun _ h ↦ hi (mem_union_left _ h))
  have oj := b.windowOwner_eq δ B v live (fun _ h ↦ hj (mem_union_left _ h))
  rw [par] at oi
  have self : owner 0 (b.steps δ) v=v := by rw [show v=u++[k] by rfl,owner_child,ite_eq_right cross]
  have oj' := oj.trans (self.trans key.symm)
  let I : (C.shape.tableAt (C.order i)).2.1 := ⟨j.val,mem_of_mem_erase edge⟩
  let J : (C.shape.tableAt (C.order j)).2.1 := ⟨_,C.shape.incoming_mem (C.order j)⟩
  have out : C.shape.incidenceAddress hd a [] (C.order i) I=some (u,v) := by
    rw [C.shape.address_outgoing hd a [] (C.order i) ⟨j.val,edge⟩,List.nil_append,←C.child_key a edge,key]
    simp [outgoingAddress,v]
  have back : C.shape.incidenceAddress hd a [] (C.order j) J=some (v,u) := by
    rw [C.shape.address_incoming, List.nil_append]
    change incomingAddress (C.particleKey a j)=_
    rw [key]; simp [incomingAddress,v]
  have parent : J.val=i.val := (C.child_info edge).1
  dsimp only
  change (_ ↔ _) ∧ (Encodable.encode (some (v,u) : PortKey)∈windowMarks hd _ (windowOwner _ v) _ U ↔ _)
  rw [oi,oj',src,dst]
  have left := C.window_row_mark a b δ real U marks B away (C.order i) (src ▸ hi) I
  have right := C.window_row_mark a b δ real U marks B away (C.order j) (dst ▸ hj) J
  rw [out] at left; rw [back,parent] at right
  exact ⟨left,right⟩

end BRW.Simplified.Dimer
