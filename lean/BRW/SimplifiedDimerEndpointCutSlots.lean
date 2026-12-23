module

public import BRW.SimplifiedDimerEndpointEdgeReader

@[expose] public section

/-! Bijection between the free cuts of a realized ranked endpoint and the addressed slots read in a bounded spatial window. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The oriented child slot of a nonroot representative. The value at the empty word is immaterial for cuts. -/
def parentSlot (w : List ℕ) : List ℕ × ℕ := (w.dropLast,w.getLastD 0)

/-- A physical child determines its parent and its slot number. -/
theorem parentSlot_child (u : List ℕ) (k : ℕ) : parentSlot (u++[k])=(u,k) := by simp [parentSlot]

/-- A crossing between two retained particles determines a unique ranked child row together with both its native owners. -/
theorem RankedChart.endpoint_child (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (u : List ℕ) (k : ℕ) (live : u++[k]∈b.1.parents)
    (cross : base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) (u++[k]))) :
    ∃ i j, C.childRow i j ∧ C.particleKey a j=u++[k] ∧ owner 0 (b.steps δ) u=C.particleKey a i := by
  have self : owner 0 (b.steps δ) (u++[k])=u++[k] := by rw [owner_child,ite_eq_right cross]
  obtain ⟨j,key⟩ := (C.rank_keys a b δ gap real _).mp (mem_image.mpr ⟨_,live,self⟩)
  have nonroot : j≠C.rootRank := by rintro rfl; rw [C.root_key a] at key; simp at key
  obtain ⟨i,edge⟩ := C.parent_exists nonroot
  obtain ⟨w,l,word,slot⟩ := C.child_slot a _ real edge
  have eq := congrArg parentSlot (word.symm.trans key)
  simp only [parentSlot_child,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨i,j,edge,key,slot.2.1⟩

/-- The finite window sees exactly the eligible cuts of the single
realized chart, including both mark bits, the actual spine, and the cutoff on the number of root colonies. -/
theorem RankedChart.window_cut_iff (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a) (t : ℕ)
    (away : position 0 (b.steps δ) b.1.exitWord∉cutWindow (latticeCube 0 (2*(t:ℝ)))) (u : List ℕ) (k : ℕ) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowFreeCut hd Q t (finiteWindow (cutWindow Q) (b.record δ)) U u k ↔
      ∃ c : NamedCut C.inventory, C.particleKey a c.far=u++[k] ∧ (cutIndices c.forest.graph c.forest.root).card≤t := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let step := b.steps δ
  let v := u++[k]
  let x := position 0 step u
  let y := position 0 step v
  have halo {z : Site d} (h : z∈withNeighbours Q) : withNeighbours (sites (base z))⊆B :=
    fun _ v ↦ mem_union_right _ (mem_biUnion.mpr ⟨z,h,v⟩)
  dsimp only
  constructor
  · rintro ⟨x',y',hu,hv,hx,hy,cross,m₁,m₂,size⟩
    obtain ⟨_,_,rfl,_⟩ := (b.windowSpine_iff ..).mp hu
    obtain ⟨live,below,rfl,_⟩ := (b.windowSpine_iff ..).mp hv
    obtain ⟨i,j,edge,key,par⟩ := C.endpoint_child a b δ gap real u k live cross
    have bits := C.window_edge_marks a b δ real U marks B away edge u k key par live cross (halo (mem_union_left _ hx)) (halo hy)
    obtain ⟨c,near,far⟩ := (C.native_cut_iff a _ real i j).mpr ⟨edge,key.symm ▸ gap.symm ▸ below,mt bits.1.mpr m₁,mt bits.2.mpr m₂⟩
    have word := far ▸ key
    refine ⟨c,word,?_⟩
    have card := (C.endpoint_cut_keys a b δ gap real c).2
    change (cutIndices c.forest.graph c.forest.root).card=(b.rootOwnerKeys δ (C.particleKey a c.far)).card at card
    rw [card,word]; exact (b.window_size_iff ..).mp size
  · rintro ⟨c,key,bound⟩
    obtain ⟨edge,path,_,_⟩ := (C.native_cut_iff a _ real c.near c.far).mp ⟨c,rfl,rfl⟩
    obtain ⟨w,l,word,slot⟩ := C.child_slot a _ real edge
    have eq := congrArg parentSlot (word.symm.trans key)
    simp only [parentSlot_child,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [gap,key] at path
    have endLive : b.1.exitWord.dropLast∈b.1.parents := b.exit_parent_mem
    have live := b.real_prefix endLive path
    have before := b.real_prefix live (List.prefix_append ..)
    have card := (C.endpoint_cut_keys a b δ gap real c).2
    change (cutIndices c.forest.graph c.forest.root).card=(b.rootOwnerKeys δ (C.particleKey a c.far)).card at card
    rw [key] at card
    have count := card ▸ bound
    have outside : ¬w++[l] <+: w := by intro h; have := h.length_le; simp at this
    have core := b.rootOwner_box δ _ t count w before outside _ rfl
    have vis := endpoints_mem_withNeighbours Q (position_child_adj 0 (b.steps δ) w l) (.inl core)
    have bits := C.window_edge_marks a b δ real U marks B away edge w l key slot.2.1 live slot.2.2 (halo vis.1) (halo vis.2)
    exact ⟨_,_,(b.windowSpine_iff ..).mpr ⟨before,(List.prefix_append ..).trans path,rfl,mem_union_left _ vis.1⟩,
      (b.windowSpine_iff ..).mpr ⟨live,path,rfl,mem_union_left _ vis.2⟩,core,vis.2,slot.2.2,
      mt bits.1.mp c.unmarkedNear,mt bits.2.mp c.unmarkedFar,(b.window_size_iff ..).mpr count⟩

/-- The addressed child slot uniquely identifies the cut even if several ranked edges use the same physical bond. -/
theorem RankedChart.cut_slot_injective (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) :
    Function.Injective (fun c : NamedCut C.inventory ↦ parentSlot (C.particleKey a c.far)) := by
  intro c e same
  have edge₁ := (C.native_cut_side a X real c).1
  have edge₂ := (C.native_cut_side a X real e).1
  obtain ⟨u,k,x,_⟩ := C.child_slot a X real edge₁
  obtain ⟨v,l,y,_⟩ := C.child_slot a X real edge₂
  change parentSlot (C.particleKey a c.far)=parentSlot (C.particleKey a e.far) at same
  rw [x,y,parentSlot_child,parentSlot_child] at same
  have far := C.particleKey_injective a (x.trans ((congrArg (fun q : List ℕ × ℕ ↦ q.1++[q.2]) same).trans y.symm))
  have near : c.near=e.near := Fin.ext (((C.child_info edge₁).1.symm.trans (congrArg C.parentLabel far)).trans (C.child_info edge₂).1)
  cases c; cases e; simp_all

end BRW.Simplified.Dimer
