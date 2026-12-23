module

public import BRW.SimplifiedDimerPublicProbes
public import BRW.SimplifiedDimerCutWindowSum

@[expose] public section

/-! Match every real incidence of the finite endpoint to the corresponding ranked row in either orientation, preserving the physical sites and both published marks. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- A ranked child edge placed at its actual oriented native particle slot. -/
def RankedChart.placedChild (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (i j : Fin C.count) (u v : List ℕ) : Prop :=
  ∃ k, v=u++[k] ∧ C.childRow i j ∧ C.particleKey a j=v ∧ owner 0 X.2 u=C.particleKey a i

/-- Match rank and particle pairs in either direction, including rows oriented toward the root. -/
def RankedChart.placedEdge (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (i j : Fin C.count) (u v : List ℕ) : Prop := C.placedChild a X i j u v ∨ C.placedChild a X j i v u

/-- All ranked representatives are retained native particles, including those not on the distinguished path. -/
theorem RankedChart.key_lives (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a) (i : Fin C.count) :
    C.particleKey a i∈b.1.parents := by
  obtain ⟨w,hw,e⟩ := mem_image.mp ((C.rank_keys a b δ gap real _).mpr ⟨i,rfl⟩)
  exact b.real_prefix hw (e ▸ owner_prefix 0 (b.steps δ) w)

/-- Every directed pair of real adjacent ranks has a native placed incidence. -/
theorem RankedChart.placed_of_adj (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) {i j : Fin C.count} (adj : C.physicalGraph.Adj i j) :
    ∃ u v, C.placedEdge a X i j u v := by
  rcases adj with edge|edge
  · obtain ⟨u,k,key,slot⟩ := C.child_slot a X real edge
    exact ⟨u,u++[k],.inl ⟨k,rfl,edge,key,slot.2.1⟩⟩
  · obtain ⟨u,k,key,slot⟩ := C.child_slot a X real edge
    exact ⟨u++[k],u,.inr ⟨k,rfl,edge,key,slot.2.1⟩⟩

/-- Conversely each genuine external particle edge is placed at its actual pair of ranks. -/
theorem RankedChart.placed_of_particles (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a) {u v : List ℕ}
    (hu : u∈b.1.parents) (hv : v∈b.1.parents) (adj : (∃ k, v=u++[k]) ∨ ∃ k, u=v++[k])
    (cross : base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) v)) :
    ∃ i j, C.placedEdge a (b.sample δ) i j u v := by
  rcases adj with ⟨k,rfl⟩|⟨k,rfl⟩
  · obtain ⟨i,j,edge,key,par⟩ := C.endpoint_child a b δ gap real u k hv cross
    exact ⟨i,j,.inl ⟨k,rfl,edge,key,par⟩⟩
  · obtain ⟨j,i,edge,key,par⟩ := C.endpoint_child a b δ gap real v k hu cross.symm
    exact ⟨i,j,.inr ⟨k,rfl,edge,key,par⟩⟩

/-- A placed edge has two living particles, a genuine external slot and precisely the ordered public sites of the ranked incidence. -/
theorem RankedChart.placed_geometry (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    {i j : Fin C.count} {u v : List ℕ} (edge : C.placedEdge a (b.sample δ) i j u v) :
    u∈b.1.parents ∧ v∈b.1.parents ∧ ((∃ k, v=u++[k]) ∨ ∃ k, u=v++[k]) ∧
    base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) v) ∧
    (position 0 (b.steps δ) u,position 0 (b.steps δ) v)=((tablePort hd (C.rows i) j).inside,(tablePort hd (C.rows i) j).outside) := by
  have child {i j : Fin C.count} {u v : List ℕ} (h : C.placedChild a (b.sample δ) i j u v) :
      u∈b.1.parents ∧ v∈b.1.parents ∧ (∃ k, v=u++[k]) ∧
      base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) v) ∧
      (position 0 (b.steps δ) u,position 0 (b.steps δ) v)=((tablePort hd (C.rows i) j).inside,(tablePort hd (C.rows i) j).outside) := by
    obtain ⟨k,rfl,ed,key,par⟩ := h
    have live := key ▸ C.key_lives a b δ gap real j
    obtain ⟨w,l,word,slot⟩ := C.child_slot a _ real ed
    have eq := congrArg parentSlot (word.symm.trans key)
    simp only [parentSlot_child,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨b.real_prefix live (List.prefix_append ..),live,⟨_,rfl⟩,slot.2.2,C.child_bond a _ real ed _ _ key⟩
  rcases edge with h|h
  · obtain ⟨hu,hv,hp,hc,xy⟩ := child h; exact ⟨hu,hv,.inl hp,hc,xy⟩
  · obtain ⟨hv,hu,hp,hc,xy⟩ := child h
    obtain ⟨_,_,ed,_,_⟩ := h
    exact ⟨hu,hv,.inr hp,hc.symm,congrArg Prod.swap (xy.trans (C.child_info ed).2.2)⟩

/-- A true mark naming another real rank always belongs to their common physical edge. -/
theorem RankedChart.mark_adj (C : RankedChart hd) {i j : Fin C.count} (h : j.val∈(C.inventory.marks i).val) : C.physicalGraph.Adj i j := by
  have hm : j.val∈(C.rows i).2.1 := (mem_powerset.mp (C.inventory.marks i).property) h
  rcases (C.row_labels i j.val).mp hm with ⟨k,adj,eq⟩|⟨_,eq⟩|⟨_,eq⟩
  · exact (Fin.ext eq : k=j) ▸ adj
  · have := j.isLt; omega
  · have := j.isLt; omega

/-- Read the two owner names and the two mark bits in either orientation
of a placed physical row, from the one spatial window of the original marked endpoint. -/
theorem RankedChart.placed_marks (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (f : List ℕ → Name) (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a)
    (Q : Finset (Site d)) (away : position 0 (b.steps δ) b.1.exitWord∉cutWindow Q)
    {i j : Fin C.count} {u v : List ℕ} (edge : C.placedEdge a (b.sample δ) i j u v)
    (hu : position 0 (b.steps δ) u∈Q) (hv : position 0 (b.steps δ) v∈Q) :
    let B := cutWindow Q
    let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
    (readName V u=f (C.particleKey a i) ∧ readMark hd V (position 0 (b.steps δ) u) u (some (u,v))=decide (j.val∈(C.inventory.marks i).val)) ∧
    (readName V v=f (C.particleKey a j) ∧ readMark hd V (position 0 (b.steps δ) v) v (some (v,u))=decide (i.val∈(C.inventory.marks j).val)) := by
  let B := cutWindow Q
  let V : MarkedWindowRecord d := (fullRead B (finiteWindow (withNeighbours B) (b.record δ)),f,U)
  have sw : V.1.1=finiteWindow B (b.record δ) := finite_fullRead_sites ..
  let one (i j : Fin C.count) (u v : List ℕ) := readName V u=f (C.particleKey a i) ∧ readMark hd V (position 0 (b.steps δ) u) u (some (u,v))=decide (j.val∈(C.inventory.marks i).val)
  have child {i j : Fin C.count} {u v : List ℕ} (h : C.placedChild a (b.sample δ) i j u v) (hi : position 0 (b.steps δ) u∈Q) (hj : position 0 (b.steps δ) v∈Q) : one i j u v ∧ one j i v u := by
    obtain ⟨lu,lv,_,cross,_⟩ := C.placed_geometry a b δ gap real (.inl h)
    obtain ⟨k,rfl,ed,key,par⟩ := h
    have left := b.windowOwner_eq δ B u lu (dimer_visible Q (mem_union_left _ hi))
    have right := b.windowOwner_eq δ B _ lv (dimer_visible Q (mem_union_left _ hj))
    have s₁ := left.trans par
    have s₂ := right.trans (show owner 0 (b.steps δ) (u++[k])=C.particleKey a j by rw [owner_child,ite_eq_right cross,key])
    have halo {x : Site d} (h : x∈Q) : withNeighbours (Dimer.sites (base x))⊆B :=
      fun _ v ↦ mem_union_right _ (mem_biUnion.mpr ⟨x,mem_union_left _ h,v⟩)
    have bs := C.window_edge_marks a b δ real U marks B away ed u k key par lv cross (halo hi) (halo hj)
    unfold one readName readMark; rw [sw]
    exact ⟨⟨congrArg f s₁,decide_eq_decide.mpr bs.1⟩,⟨congrArg f s₂,decide_eq_decide.mpr bs.2⟩⟩
  exact edge.elim (fun h ↦ child h hu hv) (fun h ↦ (child h hv hu).symm)

end BRW.Simplified.Dimer
