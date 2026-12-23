module

public import BRW.SimplifiedDimerPublicIncidences

@[expose] public section

/-! Locality of the entire published marked finite inventory at a realized free cut, for the original endpoint names and the actual addressed marking. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The formal root mark in a realized endpoint reads the rank's formal entrance, independently of the hidden terminal mark. -/
theorem RankedChart.window_root_mark (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (real : b.sample δ∈C.shape.realEvent hd a) (f : List ℕ → Name)
    (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a) (Q : Finset (Site d))
    (hQ : 0∈Q) (away : position 0 (b.steps δ) b.1.exitWord∉cutWindow Q) :
    let B := cutWindow Q
    let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
    readMark hd V 0 [] none=decide (C.count∈(C.inventory.marks C.rootRank).val) := by
  let B := cutWindow Q
  let i := C.rootRank
  let u := C.order i
  let j : (C.shape.tableAt u).2.1 := ⟨_,C.shape.incoming_mem u⟩
  have key : C.shape.nodeKey hd a u=[] := C.root_key a
  have src : base (0 : Site d)=(C.shape.tableAt u).1 := by
    have eq := C.rank_cell a _ real i
    change base (position 0 (b.steps δ) (C.particleKey a C.rootRank))=_ at eq
    rw [C.root_key a] at eq; simpa only [u,RankedChart.rows,position_nil] using eq
  have vis : withNeighbours (Dimer.sites (base (0:Site d)))⊆B := fun _ h ↦ mem_union_right _ (mem_biUnion.mpr ⟨0,mem_union_left _ hQ,h⟩)
  have hit := C.window_row_mark a b δ real U marks B away u (src ▸ vis) j
  have addr : C.shape.incidenceAddress hd a [] u j=none := by rw [C.shape.address_incoming,List.nil_append,key]; rfl
  have idx : j.val=C.count := C.root_info.choose_spec.2.2.1
  rw [addr,key,idx,←src] at hit
  change decide (_∈windowMarks hd (base 0) (windowOwner (fullRead B (finiteWindow (withNeighbours B) (b.record δ))).1 []) _ U)=_
  rw [finite_fullRead_sites]; simpa only [windowOwner,List.reverseRecOn_nil,RankedChart.inventory,u,i] using (decide_eq_decide.mpr hit)

/-- The endpoint spatial reader recovers exactly each hit query of its
ranked public data. The observation may inspect both ends of every fixed
edge; the distinguished formal exit remains hidden. -/
theorem PublicProbe.on_endpoint (q : PublicProbe d) (hd : 2≤d) (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (f : List ℕ → Name) (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a)
    (t : ℕ) (vis : q.sites⊆latticeCube 0 (2*(t:ℝ))) (away : position 0 (b.steps δ) b.1.exitWord∉cutWindow (latticeCube 0 (2*(t:ℝ))))
    (c : NamedCut C.inventory) (bound : (cutIndices c.forest.graph c.forest.root).card≤t) (e : c.forest.Join) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    let B := cutWindow Q
    let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
    let names := fun i ↦ f (C.particleKey a i)
    q.window hd Q V (parentSlot (C.particleKey a c.far)) (nameBond f (C.candidateKey a c e)) ↔
      q.holds (rankedObservation hd c.forest.root c.forest.table (fun i ↦ (c.forest.marks i).val) names,c.forest.publicCut e names) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
  let name := fun i ↦ f (C.particleKey a i)
  let D := rankedObservation hd C.inventory.root C.inventory.table (fun i ↦ (C.inventory.marks i).val) name
  let slot := parentSlot (C.particleKey a c.far)
  let key := nameBond f (C.candidateKey a c e)
  change q.window hd Q V slot key ↔ q.holds (_,c.forest.publicCut e name)
  rw [←c.observation name]
  change q.window hd Q V slot key ↔ q.holds (D,c.forest.publicCut e name)
  have sw : V.1.1=finiteWindow B (b.record δ) := finite_fullRead_sites ..
  have row (w : List ℕ) (x : Site d) : windowSite V.1.1 w=some x ↔ w∈b.1.parents ∧ position 0 (b.steps δ) w=x ∧ x∈B := by rw [sw]; exact b.windowSite_iff ..
  have cover {x : Site d} (h : x∈Q) : x∈B := mem_union_left _ (mem_union_left _ h)
  have own {w : List ℕ} {x : Site d} (hw : w∈b.1.parents) (eq : position 0 (b.steps δ) w=x) (h : x∈Q) :
      readName V w=f (owner 0 (b.steps δ) w) := by
    change f (windowOwner V.1.1 w)=_
    rw [sw,b.windowOwner_eq δ B w hw (eq.symm ▸ dimer_visible Q (mem_union_left _ h))]
  cases q with
  | dimer z H _ =>
    have near {x : Site d} (eq : base x=z) : x∈Q := vis (eq ▸ mem_sites_base x)
    constructor
    · rintro ⟨w,x,r,h,m⟩; obtain ⟨hw,p,_⟩ := (row ..).mp r
      obtain ⟨i,iKey⟩ := (C.rank_keys a b δ gap real _).mp (mem_image.mpr ⟨w,hw,rfl⟩)
      have cell := C.rank_cell a _ real i
      change base (position 0 (b.steps δ) (C.particleKey a i))=_ at cell
      rw [iKey,owner_base,p,h] at cell
      refine ⟨_,⟨i,Prod.ext rfl cell.symm⟩,?_⟩
      change f (C.particleKey a i)∈H
      rwa [iKey,←own hw p (near h)]
    · rintro ⟨n,⟨i,eq⟩,m⟩
      have hx : (C.rows i).1=z := congrArg Prod.snd eq
      have hn : name i=n := congrArg Prod.fst eq
      have hw := C.key_lives a b δ gap real i
      have cell := (C.rank_cell a _ real i).trans hx
      have self : owner 0 (b.steps δ) (C.particleKey a i)=C.particleKey a i := by
        have ent : C.shape.allowsEntrance hd 0 (formalRootPort hd).outside := by
          have h := C.entered; generalize e : C.shape=S at h ⊢; cases S with | vacant => trivial | colony _ _ _ _ => exact h
        exact (C.shape.entry_data hd a C.normal C.consistent 0 _ ent _ real (C.order i)).2.1
      refine ⟨_,_,(row ..).mpr ⟨hw,rfl,cover (near cell)⟩,cell,?_⟩
      rw [own hw rfl (near cell),self]; change name i∈H; rwa [hn]
  | root H _ =>
    have src := C.window_root_mark a b δ real f U marks Q (vis (mem_singleton_self _)) away
    change (f [],readMark hd V 0 [] none)∈H ↔ (f (C.particleKey a C.rootRank),decide (C.count∈(C.inventory.marks C.rootRank).val))∈H
    rw [src,C.root_key a]
  | fixed x y l r H _ =>
    have hx : x∈Q := vis (mem_insert_self ..)
    have hy : y∈Q := vis (mem_insert_of_mem (mem_singleton_self _))
    constructor
    · rintro ⟨marked,cross,u,v,adj,ru,rv,mu,mv,hn⟩
      obtain ⟨lu,rfl,_⟩ := (row ..).mp ru; obtain ⟨lv,rfl,_⟩ := (row ..).mp rv
      obtain ⟨i,j,edge⟩ := C.placed_of_particles a b δ gap real lu lv adj cross
      obtain ⟨⟨nu,bu⟩,⟨nv,bv⟩⟩ := C.placed_marks a b δ gap real f U marks Q away edge hx hy
      have xy := (C.placed_geometry a b δ gap real edge).2.2.2.2
      have ml := mu.symm.trans bu; have mr := mv.symm.trans bv
      have m : j.val∈(C.inventory.marks i).val ∨ i.val∈(C.inventory.marks j).val := by simpa only [ml,mr,Bool.or_eq_true,decide_eq_true_eq] using marked
      refine ⟨name i,name j,⟨i,j,m,?_⟩,?_⟩
      · simp only [Prod.mk.injEq,true_and]
        exact ⟨congrArg Prod.fst xy,congrArg Prod.snd xy,ml,mr⟩
      · change (f (C.particleKey a i),f (C.particleKey a j))∈H
        rwa [←nu,←nv]
    · rintro ⟨n,m,⟨i,j,flag,eq⟩,h⟩
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using eq : n=name i ∧ m=name j ∧ x=_ ∧ y=_ ∧ l=_ ∧ r=_)
      have adj := flag.elim (fun h ↦ C.mark_adj h) (fun h ↦ (C.mark_adj h).symm)
      obtain ⟨u,v,edge⟩ := C.placed_of_adj a _ real adj
      obtain ⟨hu,hv,path,cross,xy⟩ := C.placed_geometry a b δ gap real edge
      have px : position 0 (b.steps δ) u=(tablePort hd (C.inventory.table i) j).inside := congrArg Prod.fst xy
      have py : position 0 (b.steps δ) v=(tablePort hd (C.inventory.table i) j).outside := congrArg Prod.snd xy
      obtain ⟨⟨nu,bu⟩,⟨nv,bv⟩⟩ := C.placed_marks a b δ gap real f U marks Q away edge (px.symm ▸ hx) (py.symm ▸ hy)
      refine ⟨by simpa only [Bool.or_eq_true,decide_eq_true_eq] using flag,?_,u,v,path,(row ..).mpr ⟨hu,px,cover hx⟩,(row ..).mpr ⟨hv,py,cover hy⟩,?_,?_,?_⟩
      · exact fun he ↦ cross ((congrArg base px).trans (he.trans (congrArg base py).symm))
      · exact px ▸ bu
      · exact py ▸ bv
      · rwa [nu,nv]
  | side H _ =>
    obtain ⟨w,k,eq,_⟩ := C.child_slot a _ real (C.native_cut_side a _ real c).1
    have v : slot.1++[slot.2]=C.particleKey a c.far := by dsimp [slot]; rw [eq,parentSlot_child]
    have cs := (C.endpoint_cut_keys a b δ gap real c).2
    have names := b.window_root_names δ (C.particleKey a c.far) t (cs ▸ bound) f
    have ids := (C.endpoint_cut_keys a b δ gap real c).1
    have sets : windowRootNames Q V.1.1 f (slot.1++[slot.2])=(c.forest.publicCut e name).1 := by
      rw [v,sw,names]
      change f '' (b.rootOwnerKeys δ (C.particleKey a c.far) : Set _) = name '' _
      change _=b.rootOwnerKeys δ (C.particleKey a c.far) at ids
      rw [←ids,Finset.coe_image,Set.image_image]
    change (∃ w x, ¬slot.1++[slot.2] <+: w ∧ windowSite V.1.1 w=some x ∧ x∈Q ∧ readName V w∈H) ↔ ∃ n∈(c.forest.publicCut e name).1, n∈H
    rw [←sets]
    exact ⟨fun ⟨w,x,h,r,inQ,m⟩ ↦ ⟨_,⟨w,x,h,r,inQ,rfl⟩,m⟩,fun ⟨_,⟨w,x,h,r,inQ,rfl⟩,m⟩ ↦ ⟨w,x,h,r,inQ,m⟩⟩
  | bond H hm => rfl

end BRW.Simplified.Dimer
