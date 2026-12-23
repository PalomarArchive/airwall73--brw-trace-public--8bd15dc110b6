module

public import BRW.SimplifiedDimerEndpointSupport
public import BRW.SimplifiedDimerForestProbability

@[expose] public section

/-! Canonical marked shapes on the two actual ordinary components with
one common name ranking and the distinct formal entrance labels. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- At any ordinary root the formal entrance points in the second coordinate direction, including when the physical root is the second site of its dimer. -/
def ordinaryFormalPort (hd : 2≤d) (x : Site d) : Port (base x) where
  inside := x
  outside := x+dirVec (formalExitDir hd)
  inside_mem := mem_sites_base x
  outside_notMem := fun h ↦ formalExitDir_cross hd x ((base_eq_iff ..).mpr h).symm
  adjacent := ⟨(formalExitDir hd).1,.inl (by rw [show dirVec (formalExitDir hd)=unit (formalExitDir hd).1 from by ext k; simp [formalExitDir,dirVec,unit,Pi.single_apply]])⟩

/-- Tagged genuine colony owners in one of the independently sampled ordinary components. -/
def ordinaryOwnerKeys (tag : ℕ) (x : Site d) (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) : Finset (List ℕ) :=
  hf.toFinset.image (fun w ↦ tag::owner x X.2 w)

/-- With no unread slot, normalized shape representatives enumerate exactly the tagged owners of the original ordinary component. -/
theorem BranchShape.tagged_owners (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd)
    (closed : IsEmpty S.Gaps) (hn : S.normalized) (hc : S.compatible hd) (x : Site d) (start : S.startsAt hd x)
    (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite) (real : X∈S.realEvent hd a) (tag : ℕ) :
    List.cons tag '' Set.range (S.nodeKey hd a)=↑(ordinaryOwnerKeys tag x X hf) := by
  rw [S.owner_image hd hn hc a x start X real,S.closed_realWords hd closed a X real]
  simp only [ordinaryOwnerKeys,coe_image,Set.Finite.coe_toFinset,Set.image_image]

/-- For a finite ordinary component and a specified common ranking, the whole actual tree has exactly one complete, marked, physically realized shape with its declared formal entrance. -/
theorem ordinary_shape_unique (hd : 2≤d) (x : Site d) (X : Ord.Sample d) (hf : (ordinaryTree X.1 : Set (List ℕ)).Finite)
    (labels : List ℕ → ℕ) (inj : Function.Injective labels) (j : ℕ) (avoid : ∀ w, w≠[] → labels w≠j)
    (U : (List ℕ × Table d) → Finset ℕ) (valid : ∀ q, U q⊆q.2.2.1) :
    ∃! S : BranchShape d, ∃ a : S.Assignment hd, S.enteredAt hd x (x+dirVec (formalExitDir hd)) ∧ S.normalized ∧
      S.compatible hd ∧ X∈S.realEvent hd a ∧ IsEmpty S.Gaps ∧ S.labelled hd a labels j ∧ U∈S.seedEvent hd a := by
  have height (w) (h : w∈ordinaryTree X.1) : w.length≤hf.toFinset.sup List.length := le_sup (f := List.length) (hf.mem_toFinset.mpr h)
  obtain ⟨S,a,ent,hn,hc,hX,closed,hl,mark⟩ := closed_shape_exists hd _ (base_base x) (ordinaryFormalPort hd x) X hf height labels inj j avoid (fun w T ↦ U (w,T))
  have hm : U∈S.seedEvent hd a := fun u ↦ (mark u).trans (inter_eq_left.mpr (valid _)) |>.symm
  refine ⟨S,⟨a,ent,hn,hc,hX,closed,hl,hm⟩,?_⟩
  rintro V ⟨b,ent',hn',hc',hY,c',hl',hm'⟩
  have allows (D : BranchShape d) (h : D.enteredAt hd x (x+dirVec (formalExitDir hd))) : D.allowsEntrance hd x (x+dirVec (formalExitDir hd)) := by
    cases D with | vacant => trivial | colony T j J ch => exact h
  apply labelled_shape_unique hd V S b a X x _ labels inj j (fun w T ↦ U (w,T)) (allows _ ent') (allows _ ent)
    hn' hn hc' hc hY hX hl' hl (fun u ↦ (hm' u).symm) (fun u ↦ (hm u).symm)
  ext w
  exact ⟨fun ⟨u,_⟩ ↦ (c'.false u).elim,fun ⟨u,_⟩ ↦ (closed.false u).elim⟩

/-- Both fully marked ordinary components share the ranks of the pooled real colonies. Their one sorted name vector indexes all realized nodes, without any factorial multiplicity. -/
theorem ranked_forest_shape (hd : 2≤d) (x y : Site d) (X Y : Ord.Sample d)
    (hx : (ordinaryTree X.1 : Set (List ℕ)).Finite) (hy : (ordinaryTree Y.1 : Set (List ℕ)).Finite)
    (f : List ℕ → Name) (hf : Function.Injective f) (U V : (List ℕ × Table d) → Finset ℕ)
    (hU : ∀ q, U q⊆q.2.2.1) (hV : ∀ q, V q⊆q.2.2.1) :
    let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
    let o := nameOrder K f hf
    let rank := rankLabel K o []
    ∃ (S T : BranchShape d) (a : S.Assignment hd × T.Assignment hd) (order : Fin K.card ≃ S.Nodes ⊕ T.Nodes),
      IsEmpty S.Gaps ∧ IsEmpty T.Gaps ∧ S.normalized ∧ T.normalized ∧ S.compatible hd ∧ T.compatible hd ∧
      S.enteredAt hd x (x+dirVec (formalExitDir hd)) ∧ T.enteredAt hd y (y+dirVec (formalExitDir hd)) ∧
      S.startsAt hd x ∧ T.startsAt hd y ∧ X∈S.realEvent hd a.1 ∧ Y∈T.realEvent hd a.2 ∧
      S.labelled hd a.1 (rank ∘ List.cons 0) K.card ∧ T.labelled hd a.2 (rank ∘ List.cons 1) (K.card+1) ∧
      (∀ i, forestNameKey hd S T a (order i)=(o i).val) ∧ (((X,Y),f),U,V)∈markedForestEvent hd S T order Set.univ := by
  let K := ordinaryOwnerKeys 0 x X hx ∪ ordinaryOwnerKeys 1 y Y hy
  let o := nameOrder K f hf
  let rank := rankLabel K o []
  have hn : []∉K := by simp [K,ordinaryOwnerKeys]
  obtain ⟨inj,avoid,formal,_⟩ := rankLabel_keys K o [] hn
  have hi (k : ℕ) : Function.Injective (rank ∘ List.cons k) := inj.comp fun _ _ e ↦ (List.cons.inj e).2
  obtain ⟨S,⟨a,es,ns,cs,hs,s₀,ls,ms⟩,_⟩ := ordinary_shape_unique hd x X hx (rank ∘ List.cons 0) (hi _) K.card (fun w _ ↦ avoid _) U hU
  obtain ⟨T,⟨b,et,nt,ct,ht,t₀,lt,mt⟩,_⟩ := ordinary_shape_unique hd y Y hy (rank ∘ List.cons 1) (hi _) (K.card+1)
    (fun w _ eq ↦ List.cons_ne_nil _ _ (inj (eq.trans formal.symm))) V hV
  have start (D : BranchShape d) (z : Site d) (h : D.enteredAt hd z (z+dirVec (formalExitDir hd))) : D.startsAt hd z := by
    cases D with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have sx := start S x es; have sy := start T y et
  let key := forestNameKey hd S T (a,b)
  have rangeEq : Set.range key=(K : Set (List ℕ)) := by
    rw [show (K : Set (List ℕ))=↑(ordinaryOwnerKeys 0 x X hx) ∪ ↑(ordinaryOwnerKeys 1 y Y hy) from coe_union _ _,
      ← S.tagged_owners hd a s₀ ns cs x sx X hx hs 0,← T.tagged_owners hd b t₀ nt ct y sy Y hy ht 1]
    ext w; constructor
    · rintro ⟨i,rfl⟩; cases i with
      | inl u => exact .inl ⟨_,Set.mem_range_self u,rfl⟩
      | inr u => exact .inr ⟨_,Set.mem_range_self u,rfl⟩
    · rintro (⟨_,⟨u,rfl⟩,rfl⟩ | ⟨_,⟨u,rfl⟩,rfl⟩)
      · exact ⟨.inl u,rfl⟩
      · exact ⟨.inr u,rfl⟩
  let e := (Equiv.ofInjective key (forestNameKey_injective ..)).trans (Equiv.subtypeEquivRight (fun w ↦ Set.ext_iff.mp rangeEq w))
  let en := o.trans e.symm
  have keys (i) : key (en i)=(o i).val := congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨S,T,(a,b),en,s₀,t₀,ns,nt,cs,ct,es,et,sx,sy,hs,ht,ls,lt,keys,(a,b),hs,ht,Set.mem_univ _,?_,ms,mt⟩
  change StrictMono (fun i ↦ f (key (en i)))
  simp only [keys]; exact nameOrder_strict K f hf

end BRW.Simplified.Dimer
