module

public import BRW.SimplifiedPooledForest

@[expose] public section

/-! Identify the common match draw by the two addresses attached to each
public crossing edge. Only genuine, sterile child addresses can take part
in a crossing. The canonical bond orientation removes a possible factor two. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- The unordered pair of actual terminal addresses in a physical matching edge. -/
def terminalKeys {g : PoolGeometry} {b : Sym2 (Site starDim)} (q : LeftTerminal g.1 g.2 b × RightTerminal g.1 g.2 b) :=
  s(q.1.val.val,q.2.val.val)

/-- Two oriented matching entries with the same unordered terminal addresses are the same entry, including their physical lattice bond. -/
theorem terminalKeys_injective (g : PoolGeometry) :
    Function.Injective (fun q : (b : Sym2 (Site starDim)) × (LeftTerminal g.1 g.2 b × RightTerminal g.1 g.2 b) ↦ terminalKeys (g := g) q.2) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have el : p.1.val=q.1.val := Subtype.ext hl
    have hb : b=c := p.1.property.1.symm.trans (el ▸ q.1.property.1)
    subst c
    exact congrArg (Sigma.mk b) (Prod.ext (Subtype.ext el) (Subtype.ext (Subtype.ext hr)))
  · have el : p.1.val=q.2.val := Subtype.ext hl
    have hb : b=c := p.1.property.1.symm.trans (el ▸ q.2.property.1)
    subst c
    exact (q.2.property.2 (el ▸ p.1.property.2)).elim

/-- A public edge actually sampled between the two given parent terminals of the forest. -/
def readsLeaves (g : PoolGeometry) (X : GeometryDraw g) (u v : List ℕ) (e : NamedEdge starDim) : Prop :=
  ∃ b, ∃ q∈X.2 b, terminalKeys (g := g) q=s((0::u,false),(1::v,false)) ∧ namedPair g.2 X.1 (forgetBondPair q)=e

/-- Address pair of the two specified facing leaves in their physical bond orientation. -/
theorem pooledPair_keys {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) :
    terminalKeys (g := poolGeometry z (c,f)) (pooledPair h)=s((0::c.1.exitWord,false),(1::f.1.exitWord,false)) := by
  rcases (pooled_oriented h).choose_spec.choose_spec with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · change s((pooledPair h).1.val.val,(pooledPair h).2.val.val)=_
    rw [show (pooledPair h).1.val=_ from hl,show (pooledPair h).2.val=_ from hr]; rfl
  · change s((pooledPair h).1.val.val,(pooledPair h).2.val.val)=_
    rw [show (pooledPair h).1.val=_ from hl,show (pooledPair h).2.val=_ from hr]; exact Sym2.eq_swap

/-- On a facing cylinder the public candidate read by these two leaves exists precisely when its one canonically oriented pair was sampled. -/
theorem readsLeaves_iff {z : Site starDim} {c f : SpatialCutPrefix} (h : facingPrefixes z c f) (X : PooledDraw z c f) (e : NamedEdge starDim) :
    readsLeaves (poolGeometry z (c,f)) X c.1.exitWord f.1.exitWord e ↔
      pooledPair h∈X.2 (pairBond c) ∧ (pooledTest h X).edge=e := by
  constructor
  · rintro ⟨b,q,hq,hs,he⟩
    have hu := terminalKeys_injective (poolGeometry z (c,f)) (a₁ := ⟨b,q⟩) (a₂ := ⟨pairBond c,pooledPair h⟩) (hs.trans (pooledPair_keys h).symm)
    cases hu
    exact ⟨hq,he⟩
  · rintro ⟨hq,he⟩; exact ⟨_,_,hq,pooledPair_keys h,he⟩

/-- Any matching record bearing these two leaf addresses forces the two actual ordinary traversals to face at the physical bond. -/
theorem readsLeaves_facing {z : Site starDim} {c f : SpatialCutPrefix} (X : PooledDraw z c f) {e : NamedEdge starDim}
    (he : readsLeaves (poolGeometry z (c,f)) X c.1.exitWord f.1.exitWord e) : facingPrefixes z c f := by
  let S := pooledSite z c f
  let near := parentTerminal (pooled_leaf_edges c f).1
  let far := parentTerminal (pooled_leaf_edges c f).2
  obtain ⟨b,q,_,hs,_⟩ := he
  have hn : near.site S=c.departureSite ∧ near.toward S=c.arrivalSite := by
    obtain ⟨k,u,hh⟩ := List.exists_cons_of_ne_nil c.1.exit_nonempty
    simp [near,S,Terminal.site,Terminal.carrier,Terminal.toward,parentTerminal,pooledSite,SpatialCutPrefix.departureSite,SpatialCutPrefix.arrivalSite,hh]
  have hf : far.site S=position z f.directions f.1.exitWord.dropLast ∧ far.toward S=position z f.directions f.1.exitWord := by
    obtain ⟨k,u,hh⟩ := List.exists_cons_of_ne_nil f.1.exit_nonempty
    simp [far,S,Terminal.site,Terminal.carrier,Terminal.toward,parentTerminal,pooledSite,hh]
  have ho := bondSides_opposite q.1 q.2
  rcases Sym2.eq_iff.mp hs with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have a : q.1.val=near := Subtype.ext hl
    have b : q.2.val=far := Subtype.ext hr
    exact ⟨hn.1.symm.trans ((a ▸ b ▸ ho.2.1).trans hf.2),hn.2.symm.trans ((a ▸ b ▸ ho.2.2).trans hf.1)⟩
  · have a : q.1.val=far := Subtype.ext hl
    have b : q.2.val=near := Subtype.ext hr
    exact ⟨hn.1.symm.trans ((a ▸ b ▸ ho.2.2.symm).trans hf.2),hn.2.symm.trans ((a ▸ b ▸ ho.2.1.symm).trans hf.1)⟩

/-- The two named records determine their two tagged leaf words uniquely whenever the names are distinct. -/
theorem readsLeaves_unique {g : PoolGeometry} {X : GeometryDraw g} (hi : Function.Injective X.1) {u v r t : List ℕ} {e : NamedEdge starDim}
    (h : readsLeaves g X u v e) (h' : readsLeaves g X r t e) : u=r ∧ v=t := by
  obtain ⟨_,q,_,hs,he⟩ := h
  obtain ⟨_,p,_,ht,hp⟩ := h'
  have heq := he.trans hp.symm
  have hl := namedTerminal_injective g.2 hi (congrArg Prod.fst heq)
  have hr := namedTerminal_injective g.2 hi (congrArg Prod.snd heq)
  have hk : terminalKeys (g := g) q=terminalKeys (g := g) p := congrArg₂ Sym2.mk (congrArg Subtype.val hl) (congrArg Subtype.val hr)
  rcases Sym2.eq_iff.mp (hs.symm.trans (hk.trans ht)) with h | h
  · simpa using h
  · simp at h

/-- In a tagged forest the child of a terminal and its carrier belong to the same component. -/
theorem terminal_carrier_tag {T : Set (List ℕ)} (hr : []∉T) (t : Terminal T) : t.carrier.val.head?=t.val.1.head? := by
  have hh := t.property.1
  cases h : t.val.1 with
  | nil => exact (hh.1 h).elim
  | cons i r =>
    cases r with
    | nil => exact (hr (by simpa [h] using hh.2.2)).elim
    | cons k v => simp [Terminal.carrier,h]; split <;> rfl

/-- Each public crossing in a good completed matching on two ordinary trees has exactly one pair of complete leaf cylinders. -/
theorem public_crossing_leaves {z : Site starDim} {c f : SpatialCutPrefix} {T U : Ord.Sample starDim}
    (hT : T∈c.ordinaryEvent) (hU : U∈f.ordinaryEvent)
    (X : PooledDraw z c f) (hi : Function.Injective X.1)
    (hm : ∀ b, Shearer.IsMatching (X.2 b) ∧ treeTruePairs _ _ (pooled_finite z c f) b⊆X.2 b) (e : NamedEdge starDim) :
    let g := poolGeometry z (c,f)
    let A := (fun s : Star (pooledVertices c f : Set _) ↦ X.1 (.inl s)) '' {s | s.val.head?=some 0}
    e∈crossing (pooledObservation X) A ↔
      ∃! i : SpatialCutPrefix × SpatialCutPrefix, (T∈i.1.ordinaryEvent ∧ U∈i.2.ordinaryEvent) ∧
        readsLeaves g X i.1.1.exitWord i.2.1.exitWord e := by
  let G : Set (List ℕ) := pooledVertices c f
  let A := (fun s : Star G ↦ X.1 (.inl s)) '' {s | s.val.head?=some 0}
  have hnil : []∉G := by simp [G,pooledVertices]
  have ha (t : Terminal G) : X.1 (.inl t.carrier)∈A ↔ t.val.1.head?=some 0 := by
    rw [← terminal_carrier_tag hnil t]
    exact ⟨fun ⟨s,hs,h⟩ ↦ (Sum.inl.inj (hi h)) ▸ hs,fun h ↦ ⟨_,h,rfl⟩⟩
  have tags (t : Terminal G) : ∃ k w, t.val.1=k::w ∧ (k=0 ∨ k=1) := by
    have h := t.property.1.2.1
    change t.val.1∈pooledVertices c f at h
    rcases mem_union.mp h with h | h <;> obtain ⟨w,_,hh⟩ := mem_image.mp h
    · exact ⟨0,w,hh.symm,Or.inl rfl⟩
    · exact ⟨1,w,hh.symm,Or.inr rfl⟩
  have fin (a : SpatialCutPrefix) {Y : Ord.Sample starDim} (hy : Y∈a.ordinaryEvent) : (ordinaryTree Y.1 : Set (List ℕ)).Finite := by
    rw [a.ordinaryEvent_tree hy,a.tree_vertices]; exact a.1.parents.finite_toSet.union (Set.finite_singleton _)
  have ht w : 0::w∈G ↔ w∈ordinaryTree T.1 := ((pooled_mem ..).1).trans (Set.ext_iff.mp (c.ordinaryEvent_tree hT) w).symm
  have hu w : 1::w∈G ↔ w∈ordinaryTree U.1 := ((pooled_mem ..).2).trans (Set.ext_iff.mp (f.ordinaryEvent_tree hU) w).symm
  constructor
  · rintro ⟨⟨_,⟨b,q,hq,rfl⟩,rfl⟩,he⟩
    change (_ ∈ A ∧ _ ∉ A) ∨ (_ ∈ A ∧ _ ∉ A) at he
    change (X.1 (.inl q.1.val.carrier)∈A ∧ X.1 (.inl q.2.val.carrier)∉A) ∨
      (X.1 (.inl q.2.val.carrier)∈A ∧ X.1 (.inl q.1.val.carrier)∉A) at he
    simp only [ha] at he
    obtain ⟨l,w,hw,hl⟩ := tags q.1.val
    obtain ⟨r,v,hv,hr⟩ := tags q.2.val
    have side : (l=0 ∧ r=1) ∨ (r=0 ∧ l=1) := by simp only [hw,hv,List.head?_cons,Option.some.injEq] at he; omega
    have hd : q.1.val.val.1≠q.2.val.val.1 := by rcases side with h | h <;> simp [hw,hv,h.1,h.2]
    obtain ⟨hh,hk⟩ := selected_leaves (pooled_finite z c f) hq (hm b).1 (hm b).2 hd
    have produce (u s : List ℕ) (h1 : OrdinaryLeaf T u) (h2 : OrdinaryLeaf U s)
        (reads : readsLeaves (poolGeometry z (c,f)) X u s (namedPair (pooledSite z c f) X.1 (forgetBondPair q))) :
        ∃! i : SpatialCutPrefix × SpatialCutPrefix, (T∈i.1.ordinaryEvent ∧ U∈i.2.ordinaryEvent) ∧
          readsLeaves (poolGeometry z (c,f)) X i.1.1.exitWord i.2.1.exitWord (namedPair (pooledSite z c f) X.1 (forgetBondPair q)) := by
      obtain ⟨a,⟨hwa,hta⟩,hua⟩ := SpatialCutPrefix.existsUnique_ordinary T h1 (fin c hT)
      obtain ⟨b,⟨hwb,hub⟩,hvb⟩ := SpatialCutPrefix.existsUnique_ordinary U h2 (fin f hU)
      refine ⟨(a,b),⟨⟨hta,hub⟩,hwa ▸ hwb ▸ reads⟩,?_⟩
      rintro i ⟨hocc,hr⟩
      obtain ⟨hu,hv⟩ := readsLeaves_unique hi hr reads
      exact Prod.ext (hua i.1 ⟨hu,hocc.1⟩) (hvb i.2 ⟨hv,hocc.2⟩)
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply produce w v (tagged_leaf q.1.val hw hh.2 hnil T ht) (tagged_leaf q.2.val hv hk.2 hnil U hu)
      exact ⟨b,q,hq,Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext hw hh.1,Prod.ext hv hk.1⟩),rfl⟩
    · apply produce v w (tagged_leaf q.2.val hv hk.2 hnil T ht) (tagged_leaf q.1.val hw hh.2 hnil U hu)
      exact ⟨b,q,hq,Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext hw hh.1,Prod.ext hv hk.1⟩),rfl⟩
  · rintro ⟨i,⟨_,⟨b,q,hq,hs,rfl⟩⟩,_⟩
    refine ⟨⟨_,⟨b,q,hq,rfl⟩,rfl⟩,?_⟩
    change (X.1 (.inl q.1.val.carrier)∈A ∧ X.1 (.inl q.2.val.carrier)∉A) ∨
      (X.1 (.inl q.2.val.carrier)∈A ∧ X.1 (.inl q.1.val.carrier)∉A)
    have h₁ := ha q.1.val
    have h₂ := ha q.2.val
    rcases Sym2.eq_iff.mp hs with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨h₁.mpr (by rw [congrArg Prod.fst hl]; rfl),fun h ↦ by have := h₂.mp h; simp [congrArg Prod.fst hr] at this⟩
    · exact Or.inr ⟨h₂.mpr (by rw [congrArg Prod.fst hr]; rfl),fun h ↦ by have := h₁.mp h; simp [congrArg Prod.fst hl] at this⟩

end BRW.Simplified
