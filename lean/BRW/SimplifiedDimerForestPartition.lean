module

public import BRW.SimplifiedDimerForestCharts

@[expose] public section

/-! Almost-sure uniqueness of the entire ranked marked chart on one
draw of the two ordinary trees, their names, and their mark fields. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d] {hd : 2≤d} {x y : Site d}

/-- Two realizations with the same injective true address labels attach
each stopped configuration to the same child, recursively. -/
theorem BranchShape.labelled_assignment_eq (hd : 2≤d) (S : BranchShape d) (a b : S.Assignment hd)
    (X : Ord.Sample d) (lab : List ℕ → ℕ) (inj : Function.Injective lab) (j₀ : ℕ)
    (ha : S.labelled hd a lab j₀) (hb : S.labelled hd b lab j₀) (xa : X∈S.realEvent hd a) (xb : X∈S.realEvent hd b) : a=b := by
  induction S generalizing X lab j₀ with
  | vacant => exact @Subsingleton.elim Unit _ a b
  | colony T j J ch ih =>
    obtain ⟨a,as⟩ := a; obtain ⟨b,bs⟩ := b
    obtain rfl := localConfig_unique hd T j X a b xa.1 xb.1 (funext fun i ↦ inj ((ha.2.1 i).symm.trans (hb.2.1 i)))
    apply congrArg (Prod.mk a); funext i
    exact ih i (as i) (bs i) (branchTrees a.val.1 X i) (fun w ↦ lab (a.val.1 i++w))
      (inj.comp (List.append_right_injective _)) (lab []) (ha.2.2 i) (hb.2.2 i) (xa.2 i) (xb.2 i)

/-- The increasing name order of a realized ordinary chart recovers
precisely the global ranks of the distinct true representatives. -/
theorem RankedForestChart.actual_ranks (C : RankedForestChart hd x y) (X Y : Ord.Sample d)
    (hx : (ordinaryTree X.1 : Set (List ℕ)).Finite) (hy : (ordinaryTree Y.1 : Set (List ℕ)).Finite)
    (f : List ℕ → Name) (hf : Function.Injective f) (U V : (List ℕ × Table d) → Finset ℕ)
    (ev : (((X,Y),f),U,V)∈markedForestEvent hd C.left C.right C.order Set.univ) :
    let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
    let lab := rankLabel K (nameOrder K f hf) []
    C.count=K.card ∧ ∃ a : C.left.Assignment hd × C.right.Assignment hd,
      X∈C.left.realEvent hd a.1 ∧ Y∈C.right.realEvent hd a.2 ∧ U∈C.left.seedEvent hd a.1 ∧ V∈C.right.seedEvent hd a.2 ∧
      C.left.labelled hd a.1 (lab ∘ List.cons 0) K.card ∧ C.right.labelled hd a.2 (lab ∘ List.cons 1) (K.card+1) ∧
      ∀ v, lab (forestNameKey hd C.left C.right a v)=(C.order.symm v).val := by
  obtain ⟨a,l,r,_,mono,mu,mv⟩ := ev
  let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
  let o := nameOrder K f hf
  let lab := rankLabel K o []
  let key := forestNameKey hd C.left C.right a
  have start (S : BranchShape d) (x y) (ent : S.enteredAt hd x y) : S.startsAt hd x := by
    cases S with | vacant => trivial | colony _ _ _ _ => exact ent.1.symm
  have rangeEq : Set.range key=(K : Set (List ℕ)) := by
    rw [show (K : Set (List ℕ))=↑(ordinaryOwnerKeys 0 x X hx) ∪ ↑(ordinaryOwnerKeys 1 y Y hy) from coe_union _ _,
      ← C.left.tagged_owners hd a.1 C.closed_l C.normal_l C.compatible_l x (start _ _ _ C.entered_l) X hx l 0,
      ← C.right.tagged_owners hd a.2 C.closed_r C.normal_r C.compatible_r y (start _ _ _ C.entered_r) Y hy r 1]
    ext w; constructor
    · rintro ⟨i,rfl⟩; cases i with
      | inl u => exact .inl ⟨_,Set.mem_range_self u,rfl⟩
      | inr u => exact .inr ⟨_,Set.mem_range_self u,rfl⟩
    · rintro (⟨_,⟨u,rfl⟩,rfl⟩ | ⟨_,⟨u,rfl⟩,rfl⟩)
      · exact ⟨.inl u,rfl⟩
      · exact ⟨.inr u,rfl⟩
  let e := (Equiv.ofInjective key (forestNameKey_injective ..)).trans (Equiv.subtypeEquivRight (fun w ↦ Set.ext_iff.mp rangeEq w))
  let indices := C.order.trans e
  have size : C.count=K.card := by simpa using Fintype.card_congr indices
  let ix := (finCongr size).trans o
  have mono' : StrictMono (fun i ↦ f (ix i).val) := fun {_ _} h ↦ nameOrder_strict K f hf (show (finCongr size _) < (finCongr size _) from h)
  have image (v : Fin C.count ≃ ↥K) : Set.range (fun i ↦ f (v i))=f '' (K : Set (List ℕ)) := by
    ext w; exact ⟨fun ⟨i,h⟩ ↦ ⟨(v i).val,(v i).property,h⟩,fun ⟨a,ha,h⟩ ↦ ⟨v.symm ⟨a,ha⟩,by simpa using h⟩⟩
  have eq := (mono.range_inj_of_wellFoundedLT mono').mp ((image indices).trans (image ix).symm)
  have ranks := (rankLabel_keys K o [] (by simp [K,ordinaryOwnerKeys])).2.2.2
  have keys (v : C.left.Nodes ⊕ C.right.Nodes) : lab (key v)=(C.order.symm v).val := by
    let i := C.order.symm v
    have addr : key (C.order i)=(ix i).val := hf (congrFun eq i)
    exact (congrArg (fun w ↦ lab (key w)) (C.order.apply_symm_apply v)).symm.trans ((congrArg lab addr).trans (ranks ((finCongr size) i)))
  refine ⟨size,a,l,r,mu,mv,?_,?_,keys⟩
  · apply (C.left.rankLayout_iff hd a.1 (lab ∘ List.cons 0) K.card (K.card+1) (fun v ↦ (C.closed_l.false v).elim)).mp
    rw [show (fun u ↦ (lab ∘ List.cons 0) (C.left.nodeKey hd a.1 u))=(fun u ↦ (C.order.symm (.inl u)).val) from funext fun u ↦ keys (.inl u),←size]
    exact C.layout_l
  · apply (C.right.rankLayout_iff hd a.2 (lab ∘ List.cons 1) (K.card+1) (K.card+1) (fun v ↦ (C.closed_r.false v).elim)).mp
    rw [show (fun u ↦ (lab ∘ List.cons 1) (C.right.nodeKey hd a.2 u))=(fun u ↦ (C.order.symm (.inr u)).val) from funext fun u ↦ keys (.inr u),←size]
    exact C.layout_r

/-- Under finite ordinary genealogies, injective names and valid marking
seeds the two source tags, both shapes and the entire pooled order are
uniquely determined. -/
theorem ordinary_charts_separate (C D : RankedForestChart hd x y) (X Y : Ord.Sample d)
    (hx : (ordinaryTree X.1 : Set (List ℕ)).Finite) (hy : (ordinaryTree Y.1 : Set (List ℕ)).Finite)
    (f : List ℕ → Name) (hf : Function.Injective f) (U V : (List ℕ × Table d) → Finset ℕ)
    (hu : ∀ q, U q⊆q.2.2.1) (hv : ∀ q, V q⊆q.2.2.1)
    (ec : (((X,Y),f),U,V)∈markedForestEvent hd C.left C.right C.order Set.univ)
    (ed : (((X,Y),f),U,V)∈markedForestEvent hd D.left D.right D.order Set.univ) : C=D := by
  let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
  let lab := rankLabel K (nameOrder K f hf) []
  obtain ⟨inj,avoid,formal,_⟩ := rankLabel_keys K (nameOrder K f hf) [] (by simp [K,ordinaryOwnerKeys])
  have hi (j : ℕ) : Function.Injective (lab ∘ List.cons j) := inj.comp fun _ _ e ↦ (List.cons.inj e).2
  obtain ⟨sc,a,ax,ay,mu,mv,al,ar,ak⟩ := C.actual_ranks X Y hx hy f hf U V ec
  obtain ⟨sd,b,bx,by',nu,nv,bl,br,bk⟩ := D.actual_ranks X Y hx hy f hf U V ed
  have el := (ordinary_shape_unique hd x X hx (lab ∘ List.cons 0) (hi _) K.card (fun _ _ ↦ avoid _) U hu).unique
    (show ∃ v, _ from ⟨a.1,C.entered_l,C.normal_l,C.compatible_l,ax,C.closed_l,al,mu⟩)
    (show ∃ v, _ from ⟨b.1,D.entered_l,D.normal_l,D.compatible_l,bx,D.closed_l,bl,nu⟩)
  have er := (ordinary_shape_unique hd y Y hy (lab ∘ List.cons 1) (hi _) (K.card+1) (fun _ _ h ↦ List.cons_ne_nil _ _ (inj (h.trans formal.symm))) V hv).unique
    (show ∃ v, _ from ⟨a.2,C.entered_r,C.normal_r,C.compatible_r,ay,C.closed_r,ar,mv⟩)
    (show ∃ v, _ from ⟨b.2,D.entered_r,D.normal_r,D.compatible_r,by',D.closed_r,br,nv⟩)
  have size := sc.trans sd.symm
  cases C; cases D; dsimp only at el er size ⊢; subst_vars
  have left := BranchShape.labelled_assignment_eq hd _ a.1 b.1 X _ (hi 0) _ al bl ax bx
  have right := BranchShape.labelled_assignment_eq hd _ a.2 b.2 Y _ (hi 1) _ ar br ay by'
  obtain rfl : a=b := Prod.ext left right
  congr 1
  apply Equiv.symm_bijective.injective
  exact Equiv.ext fun u ↦ Fin.ext ((ak u).symm.trans (bk u))

/-- There are only countably many finite marked shapes with a pooled
order, even when both pieces consist of a single real colony. -/
instance countableForestChart (hd : 2≤d) (x y : Site d) : Countable (RankedForestChart hd x y) := by
  let code (C : RankedForestChart hd x y) := (⟨C.left,C.right,C.count,C.order⟩ : (S T : BranchShape d) × (n : ℕ) × (Fin n ≃ S.Nodes ⊕ T.Nodes))
  apply Function.Injective.countable (f := code)
  rintro ⟨S,T,n,e,_,_,_,_,_,_,_,_,_,_⟩ ⟨U,V,m,f,_,_,_,_,_,_,_,_,_,_⟩ h
  have l := congrArg Sigma.fst h; change S=U at l; subst U
  have r := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have rs := congrArg Sigma.fst r; change T=V at rs; subst V
  have nd := eq_of_heq (Sigma.mk.inj_iff.mp r).2
  have sz := congrArg Sigma.fst nd; change n=m at sz; subst m
  obtain rfl : e=f := eq_of_heq (Sigma.mk.inj_iff.mp nd).2
  rfl

/-- The native pair of ordinary trees has exactly one whole ranked chart
on a full-measure set, including a single shared draw of all names. -/
theorem native_forest_partition (p : CriticalOffspring) (hd : 2≤d) (x y : Site d) :
    ∀ᵐ Y ∂markedForestLaw p hd, ∃! C : RankedForestChart hd x y, Y∈markedForestEvent hd C.left C.right C.order Set.univ := by
  let μ := Ord.law p d
  let m := seedLaw p hd
  let _ : IsProbabilityMeasure m := by dsimp [m,seedLaw]; infer_instance
  have one : ∀ᵐ X : Ord.Sample d ∂μ, (ordinaryTree X.1 : Set (List ℕ)).Finite := Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  have pair : ∀ᵐ X ∂μ.prod μ, (ordinaryTree X.1.1 : Set (List ℕ)).Finite ∧ (ordinaryTree X.2.1 : Set (List ℕ)).Finite :=
    (Measure.quasiMeasurePreserving_fst.ae one).and (Measure.quasiMeasurePreserving_snd.ae one)
  have aux : ∀ᵐ X ∂(μ.prod μ).prod (nameLaw (List ℕ)), ((ordinaryTree X.1.1.1 : Set (List ℕ)).Finite ∧ (ordinaryTree X.1.2.1 : Set (List ℕ)).Finite) ∧ Function.Injective X.2 :=
    (Measure.quasiMeasurePreserving_fst.ae pair).and (Measure.quasiMeasurePreserving_snd.ae (names_injective_ae (List ℕ)))
  have marks : ∀ᵐ X ∂m.prod m, (∀ q, X.1 q⊆q.2.2.1) ∧ (∀ q, X.2 q⊆q.2.2.1) :=
    (Measure.quasiMeasurePreserving_fst.ae (seed_valid_ae p hd)).and (Measure.quasiMeasurePreserving_snd.ae (seed_valid_ae p hd))
  filter_upwards [named_forest_chart_ae p hd x y,Measure.quasiMeasurePreserving_fst.ae aux,Measure.quasiMeasurePreserving_snd.ae marks] with Y ev a b
  obtain ⟨C,hc⟩ := ev
  exact ⟨C,hc,fun D he ↦ ordinary_charts_separate D C _ _ a.1.1 a.1.2 _ a.2 _ _ b.1 b.2 he hc⟩

end BRW.Simplified.Dimer
