module

public import BRW.SimplifiedDimerEndpointCutSlots

@[expose] public section

/-! Read the selected directed physical bond and sum every bounded cut of a realized endpoint chart with the same multiplicity as the spatial reader. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

/-- The named bond of an addressed slot in a spatial record, with both
owners retained even at coincident visits. The default is used only off observed rows. -/
def windowBond (W : Window d) (f : List ℕ → Name) (slot : List ℕ × ℕ) : Name × Name × Site d × Site d :=
  let u := slot.1
  let v := u++[slot.2]
  (f (windowOwner W u),f (windowOwner W v),(windowSite W u).getD 0,(windowSite W v).getD 0)

/-- The original physical sites of a real child incidence in the ranked table, oriented away from the root. -/
theorem RankedChart.child_bond (C : RankedChart hd) (a : C.shape.Assignment hd) (X : Ord.Sample d)
    (real : X∈C.shape.realEvent hd a) {i j : Fin C.count} (edge : C.childRow i j) (u : List ℕ) (k : ℕ)
    (key : C.particleKey a j=u++[k]) :
    (position 0 X.2 u,position 0 X.2 (u++[k]))=((tablePort hd (C.rows i) j).inside,(tablePort hd (C.rows i) j).outside) := by
  have start : C.shape.startsAt hd 0 := by
    have h := C.entered; generalize e : C.shape=S at h ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact h.1.symm
  have eq := C.shape.exit_sites hd a C.consistent 0 start X real (C.order i) ⟨j.val,edge⟩
  dsimp only at eq
  rw [←C.child_key a edge,key,List.dropLast_concat] at eq
  exact eq

/-- For an eligible actual cut the selected slot reads the same named
oriented physical bond as the true candidate of the residual forest. -/
theorem RankedChart.window_selected_bond (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (c : NamedCut C.inventory) (t : ℕ) (bound : (cutIndices c.forest.graph c.forest.root).card≤t) (f : List ℕ → Name) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    windowBond (finiteWindow (cutWindow Q) (b.record δ)) f (parentSlot (C.particleKey a c.far))=
      nameBond f (C.candidateKey a c c.candidate) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  have edge := (C.native_cut_side a _ real c).1
  obtain ⟨u,k,key,slot⟩ := C.child_slot a _ real edge
  have below := ((C.native_cut_iff a _ real c.near c.far).mp ⟨c,rfl,rfl⟩).2.1
  rw [gap,key] at below
  have live := b.real_prefix (b.exit_parent_mem) below
  have before := b.real_prefix live (List.prefix_append ..)
  have card := (C.endpoint_cut_keys a b δ gap real c).2
  change (cutIndices c.forest.graph c.forest.root).card=(b.rootOwnerKeys δ (C.particleKey a c.far)).card at card
  rw [key] at card
  have outside : ¬u++[k] <+: u := by intro h; have := h.length_le; simp at this
  have core := b.rootOwner_box δ _ t (card ▸ bound) u before outside _ rfl
  have vis := endpoints_mem_withNeighbours Q (position_child_adj 0 (b.steps δ) u k) (.inl core)
  have read₁ := (b.windowSite_iff δ (cutWindow Q) u _).mpr ⟨before,rfl,mem_union_left _ vis.1⟩
  have read₂ := (b.windowSite_iff δ (cutWindow Q) (u++[k]) _).mpr ⟨live,rfl,mem_union_left _ vis.2⟩
  have own₁ := b.windowOwner_eq δ _ u before (dimer_visible Q vis.1)
  have own₂ := b.windowOwner_eq δ _ _ live (dimer_visible Q vis.2)
  have o₁ := own₁.trans slot.2.1
  have cross : base (position 0 (b.steps δ) u)≠base (position 0 (b.steps δ) (u++[k])) := slot.2.2
  have o₂ := own₂.trans (show owner 0 (b.steps δ) (u++[k])=C.particleKey a c.far by rw [owner_child,ite_eq_right cross,key])
  change windowBond (finiteWindow (cutWindow Q) (b.record δ)) f (parentSlot (C.particleKey a c.far))=_
  rw [key,parentSlot_child]
  change (f (windowOwner _ u),f (windowOwner _ (u++[k])),(windowSite _ u).getD 0,(windowSite _ (u++[k])).getD 0)=_
  rw [o₁,o₂,read₁,read₂]
  exact congrArg (fun xy : Site d × Site d ↦ (f (C.particleKey a c.near), f (C.particleKey a c.far),xy)) (C.child_bond a _ real edge u k key)

/-- Sum over every actual marked cut of a finite endpoint, with a fixed
root-size cutoff, by enumerating its spatial window's addressed slots. -/
theorem RankedChart.endpoint_slot_sum (C : RankedChart hd) (a : C.shape.Assignment hd) (b : EndpointCode d) (δ : Dir d)
    (gap : C.shape.gapKey hd a C.gap=b.1.exitWord) (real : b.sample δ∈C.shape.realEvent hd a)
    (U : (List ℕ × Table d) → Finset ℕ) (marks : U∈C.shape.addressSeedEvent hd a) (t : ℕ)
    (away : position 0 (b.steps δ) b.1.exitWord∉cutWindow (latticeCube 0 (2*(t:ℝ)))) (g : List ℕ × ℕ → ℝ≥0∞) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    (∑' u : List ℕ × ℕ, if windowFreeCut hd Q t (finiteWindow (cutWindow Q) (b.record δ)) U u.1 u.2 then g u else 0)=
      ∑' c : NamedCut C.inventory, if (cutIndices c.forest.graph c.forest.root).card≤t then g (parentSlot (C.particleKey a c.far)) else 0 := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let A := {c : NamedCut C.inventory | (cutIndices c.forest.graph c.forest.root).card≤t}
  let B := {u : List ℕ × ℕ | windowFreeCut hd Q t (finiteWindow (cutWindow Q) (b.record δ)) U u.1 u.2}
  let key (c : NamedCut C.inventory) := parentSlot (C.particleKey a c.far)
  have mem (c : A) : key c.val∈B := by
    obtain ⟨w,k,e,_⟩ := C.child_slot a _ real (C.native_cut_side a _ real c.val).1
    have eq : key c.val=(w,k) := by simp only [key,e,parentSlot_child]
    rw [eq]
    exact (C.window_cut_iff a b δ gap real U marks t away w k).mpr ⟨c.val,e,c.property⟩
  let f (c : A) : B := ⟨key c.val,mem c⟩
  have bij : Function.Bijective f := by
    refine ⟨fun c e h ↦ Subtype.ext (C.cut_slot_injective a _ real (congrArg Subtype.val h)),?_⟩
    rintro ⟨⟨u,k⟩,h⟩
    obtain ⟨c,e,sz⟩ := (C.window_cut_iff a b δ gap real U marks t away u k).mp h
    exact ⟨⟨c,sz⟩,Subtype.ext (by change parentSlot (C.particleKey a c.far)=(u,k); rw [e,parentSlot_child])⟩
  have eq : (∑' u, B.indicator g u)=∑' c, A.indicator (g ∘ key) c := by
    rw [←tsum_subtype B g,←tsum_subtype A (g ∘ key)]
    exact ((Equiv.ofBijective f bij).tsum_eq fun u : B ↦ g u.val).symm
  simpa only [Set.indicator_apply,A,B,Q,key,Set.mem_ofPred_eq,Function.comp_apply] using eq

end BRW.Simplified.Dimer
