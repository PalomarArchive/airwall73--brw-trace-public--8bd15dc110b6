module

public import BRW.SimplifiedDimerLayout
public import BRW.SimplifiedDimerEndpointSupport
public import BRW.SimplifiedDimerEndpointProbability

@[expose] public section

/-! Identifying a named probability event with the unique original
rank-labelled shape. The intrinsic check on the ordered diagram recovers
the ranks of the actual owner words all the way to the hidden slot. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- For any one-slot shape realized at the original endpoint, the complete set of its representative words is the true finite owner set of that endpoint. -/
theorem BranchShape.endpoint_owners (hd : 2≤d) (S : BranchShape d) (hn : S.normalized) (hc : S.compatible hd)
    (hs : S.startsAt hd 0) (a : S.Assignment hd) (v : S.Gaps) (hu : ∀ j, j=v) (δ : Dir d) (c : EndpointCode d)
    (hv : S.gapKey hd a v=c.1.exitWord) (real : c.sample δ∈S.realEvent hd a) : Set.range (S.nodeKey hd a)=↑(c.realOwners δ) := by
  have words : S.realWords hd a=c.1.parents := by
    ext w; rw [S.one_slot_domain hd a v hu real,hv]; exact (c.1.rootSide w).symm
  rw [S.owner_image hd hn hc a 0 hs _ real,words,EndpointCode.realOwners,coe_image]; rfl

/-- An intrinsic complete marked diagram with the canonical numerical roles for real neighbours, formal root and formal exit. -/
structure RankedChart (hd : 2≤d) where
  shape : BranchShape d
  count : ℕ
  order : Fin count ≃ shape.Nodes
  gap : shape.Gaps
  only_gap : ∀ i, i=gap
  entered : shape.enteredAt hd 0 (formalRootPort hd).outside
  normal : shape.normalized
  consistent : shape.compatible hd
  layout : shape.rankLayout (fun v ↦ (order.symm v).val) count (count+1)

/-- In any marked subtree the rank at its first node together with the exit labels fixes the ranks at every real descendant. -/
theorem BranchShape.ranks_from_first (S : BranchShape d) (a b : S.Nodes → ℕ) (inA inB gap : ℕ)
    (ha : S.rankLayout a inA gap) (hb : S.rankLayout b inB gap)
    (hr : S.firstRank a gap=S.firstRank b gap) : a=b := by
  induction S generalizing inA inB with
  | vacant => funext u; exact Empty.elim u
  | colony T j J ch ih =>
    funext u; cases u with
    | none => exact hr
    | some p =>
      obtain ⟨i,u⟩ := p
      exact congrFun (ih i _ _ _ _ (ha.2 i).2 (hb.2 i).2 ((ha.2 i).1.symm.trans (hb.2 i).1)) u

/-- Two complete rank layouts on the same ordered shape give the same name order. Every nonroot rank is read at its parent; bijectivity determines the remaining root rank. -/
theorem BranchShape.order_unique (S : BranchShape d) (n g : ℕ) (a b : Fin n ≃ S.Nodes)
    (ha : S.rankLayout (fun u ↦ (a.symm u).val) n g) (hb : S.rankLayout (fun u ↦ (b.symm u).val) n g) : a=b := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro u
  cases S with
  | vacant => exact Empty.elim u
  | colony T j J ch =>
    have nonroot (i) (v : (ch i).Nodes) : a.symm (some ⟨i,v⟩)=b.symm (some ⟨i,v⟩) := by
      apply Fin.ext
      exact congrFun ((ch i).ranks_from_first _ _ _ _ _ (ha.2 i).2 (hb.2 i).2 ((ha.2 i).1.symm.trans (hb.2 i).1)) v
    cases u with
    | some p => exact nonroot p.1 p.2
    | none =>
      obtain ⟨v,h⟩ := a.symm.surjective (b.symm none)
      cases v with
      | none => exact h
      | some q => exact (Option.some_ne_none _ (b.symm.injective ((nonroot q.1 q.2).symm.trans h))).elim

/-- On a complete original endpoint the intrinsic shape determines the whole chart, including its distinguished gap and the full ordering of names. -/
theorem RankedChart.shape_injective (hd : 2≤d) : Function.Injective (RankedChart.shape (hd := hd)) := by
  rintro ⟨S,n,a,v,hu,he,hn,hc,ha⟩ ⟨T,m,b,w,hv,ht,hm,hx,hb⟩ eq
  change S=T at eq; subst T
  have size : n=m := by simpa using Fintype.card_congr (a.trans b.symm)
  subst m
  obtain rfl := S.order_unique n (n+1) a b ha hb
  obtain rfl := hu w
  rfl

/-- Once a realized endpoint and its true names are fixed, every actual
assignment in increasing name order has the intrinsic neighbour ranks,
independently of the seed field used later for marking. -/
theorem RankedChart.assignment_labelled {hd : 2≤d} (C : RankedChart hd) (c : EndpointCode d) (δ : Dir d)
    (f : List ℕ → Name) (hf : Function.Injective f) (a : C.shape.Assignment hd)
    (hv : C.shape.gapKey hd a C.gap=c.1.exitWord) (he : c.sample δ∈C.shape.realEvent hd a)
    (mono : StrictMono (fun i ↦ f (C.shape.nodeKey hd a (C.order i)))) :
    let K := c.realOwners δ
    C.shape.labelled hd a (rankLabel K (nameOrder K f hf) c.1.exitWord) K.card := by
  let K := c.realOwners δ
  let o := nameOrder K f hf
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered
    generalize eq : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony T j J ch => exact h.1.symm
  have im := C.shape.endpoint_owners hd C.normal C.consistent start a C.gap C.only_gap δ c hv he
  let k := C.shape.nodeKey hd a
  let owners : C.shape.Nodes ≃ ↥K := (Equiv.ofInjective k (C.shape.nodeKey_injective hd a)).trans
    (Equiv.subtypeEquivRight (fun w ↦ Set.ext_iff.mp im w))
  let indices := C.order.trans owners
  have size : C.count=K.card := by simpa using Fintype.card_congr indices
  let ix := (finCongr size).trans o
  have mono' : StrictMono (fun i ↦ f (ix i).val) := fun {_ _} h ↦ nameOrder_strict K f hf (show (finCongr size _) < (finCongr size _) from h)
  have image (p : Fin C.count ≃ ↥K) : Set.range (fun i ↦ f (p i))=f '' (K : Set (List ℕ)) := by
    ext v; exact ⟨fun ⟨i,h⟩ ↦ ⟨(p i).val,(p i).property,h⟩,fun ⟨w,hw,h⟩ ↦ ⟨p.symm ⟨w,hw⟩,by simpa using h⟩⟩
  have eq := (mono.range_inj_of_wellFoundedLT mono').mp ((image indices).trans (image ix).symm)
  let rank := rankLabel K o c.1.exitWord
  obtain ⟨_,_,gapRank,rankKey⟩ := rankLabel_keys K o c.1.exitWord (c.vacancy_not_owner δ)
  have key (u : C.shape.Nodes) : rank (k u)=(C.order.symm u).val := by
    let i := C.order.symm u
    have addr : k (C.order i)=(ix i).val := hf (congrFun eq i)
    have val := rankKey ((finCongr size) i)
    exact (congrArg (fun v ↦ rank (k v)) (C.order.apply_symm_apply u)).symm.trans ((congrArg rank addr).trans val)
  have vacuum (u) : rank (C.shape.gapKey hd a u)=K.card+1 := by rw [C.only_gap u,hv]; exact gapRank
  have layout := C.layout
  have ranks : (fun v ↦ rank (C.shape.nodeKey hd a v))=(fun v ↦ (C.order.symm v).val) := funext key
  have lab := (C.shape.rankLayout_iff hd a rank K.card (K.card+1) vacuum).mp (by rw [ranks,← size]; exact layout)
  exact lab

/-- The rank condition in a prescribed chart and strict ordering of genuine names force its realized shape to be the unique intrinsic shape of the original endpoint. -/
theorem RankedChart.represents {hd : 2≤d} (C : RankedChart hd) (c : EndpointCode d) (δ : Dir d)
    (f : List ℕ → Name) (hf : Function.Injective f) (U : (List ℕ × Table d) → Finset ℕ) {B : Set (Fin C.count → Name)}
    (event : (c.record δ,f,U)∈C.shape.namedShapeEvent hd C.gap δ C.order B) :
    RepresentsEndpoint hd c δ f hf U C.shape := by
  obtain ⟨a,⟨e,hr,hv,he⟩,_,mono,marks⟩ := event
  have heq : e=c := (endpointCode_record_injective δ hr).symm
  subst e
  exact ⟨a,C.gap,C.entered,C.normal,C.consistent,he,C.only_gap,hv,C.assignment_labelled c δ f hf a hv he mono,marks⟩

/-- Distinct intrinsic shapes have disjoint endpoint events on the full-measure domain of valid names, valid seed tables and the prescribed external slot. -/
theorem ranked_charts_separate (hd : 2≤d) (c : EndpointCode d) (f : List ℕ → Name) (hf : Function.Injective f)
    (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) (C D : RankedChart hd)
    {B : Set (Fin C.count → Name)} {A : Set (Fin D.count → Name)}
    (hC : (c.record (formalExitDir hd),f,U)∈C.shape.namedShapeEvent hd C.gap (formalExitDir hd) C.order B)
    (hD : (c.record (formalExitDir hd),f,U)∈D.shape.namedShapeEvent hd D.gap (formalExitDir hd) D.order A) : C.shape=D.shape := by
  obtain ⟨_,_,u⟩ := ranked_endpoint_unique hd c _ (c.formal_cross hd) f hf U valid
  exact (u _ (C.represents c _ f hf U hC)).trans (u _ (D.represents c _ f hf U hD)).symm

end BRW.Simplified.Dimer
