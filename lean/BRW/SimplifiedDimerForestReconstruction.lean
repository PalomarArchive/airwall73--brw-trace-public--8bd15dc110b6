module

public import BRW.SimplifiedDimerForestInventory

@[expose] public section

/-! Both directions of the correspondence between the full ranked
ordinary two-tree chart and its marked physical residual forest. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d}

/-- The outward formal port at zero coincides with the prescribed positive
second coordinate at the first ordinary root. -/
theorem root_formal_direction (hd : 2≤d) : (formalRootPort hd).outside=(0 : Site d)+dirVec (formalExitDir hd) := by
  simp [formalRootPort,formalExitDir,dirVec_eq_unit]

/-- The two ordinary shapes reconstructed from every legal residual
forest, with the pooled order and all original rank layouts. -/
def NamedForestInventory.rankedOrdinary (F : NamedForestInventory hd n) (z : Site d) (ok : formalPlacement hd z F.root F.tip F.table) :
    RankedForestChart hd 0 z := by
  let b (s : Bool) := F.buildPiece s (F.firstRank s)
  let part (s : Bool) := (b s).nodes.trans (F.pieceRootEquiv s)
  let e := (Equiv.sumCongr (part false) (part true)).trans F.piecesEquiv
  have parent (s : Bool) : F.pieceEntrance s (F.firstRank s)=NamedForestInventory.formalLabel n s := by simp [NamedForestInventory.pieceEntrance,NamedForestInventory.firstRank]
  have ent (s : Bool) : (b s).shape.enteredAt hd (if s then z else 0) ((if s then z else 0)+dirVec (formalExitDir hd)) := by
    have h := (b s).entered
    rw [parent] at h
    have bond : ((tablePort hd (F.table (F.firstRank s).val) (NamedForestInventory.formalLabel n s)).inside,
        (tablePort hd (F.table (F.firstRank s).val) (NamedForestInventory.formalLabel n s)).outside)=((if s then z else 0),(if s then z else 0)+dirVec (formalExitDir hd)) := by
      cases s with
      | false => exact ok.1.trans (Prod.ext rfl (root_formal_direction hd))
      | true => exact ok.2
    exact (congrArg₂ (fun x y ↦ (b s).shape.enteredAt hd x y) (congrArg Prod.fst bond) (congrArg Prod.snd bond)).mp h
  refine ⟨(b false).shape,(b true).shape,n,e.symm,(b false).closed,(b true).closed,(b false).normal,(b true).normal,
    (b false).compatible,(b true).compatible,ent false,ent true,?_,?_⟩
  · have h := (b false).layout; rw [parent] at h; exact h
  · have h := (b true).layout; rw [parent] at h; exact h

/-- The ordinary chart built at the two distinct entrances has the
initial ranks of both roots, its exact original tables and all marks. -/
theorem NamedForestInventory.rankedOrdinary_rows (F : NamedForestInventory hd n) (z : Site d) (ok : formalPlacement hd z F.root F.tip F.table) :
    (F.rankedOrdinary z ok).physicalRows=⟨n,F.root,F.tip,F.table,fun i ↦ (F.marks i).val⟩ := by
  let C := F.rankedOrdinary z ok
  let D := F.ordinaryDiagram z ok
  let b (s : Bool) := F.buildPiece s (F.firstRank s)
  have l : C.head false=F.root := Fin.ext ((C.piece_head false).choose_spec.1.symm.trans (b false).head)
  have r : C.head true=F.tip := Fin.ext ((C.piece_head true).choose_spec.1.symm.trans (b true).head)
  exact congrArg (Sigma.mk n) (Prod.ext l (Prod.ext r (Prod.ext (funext D.tables) (funext D.marks))))

/-- Reading the physical rows of any complete ordinary chart and
orienting its residual forest at its two genuine roots returns that chart. -/
theorem RankedForestChart.inventory_reroot {z : Site d} (C : RankedForestChart hd 0 z) :
    C.inventory.rankedOrdinary z C.actual_placement=C :=
  RankedForestChart.physicalRows_injective (C.inventory.rankedOrdinary_rows z C.actual_placement)

/-- All physical data of the residual graph are recovered when its
two rooted shapes and their pooled name order are read. -/
theorem NamedForestInventory.reroot_inventory (F : NamedForestInventory hd n) (z : Site d) (ok : formalPlacement hd z F.root F.tip F.table) :
    (F.rankedOrdinary z ok).inventory=F := by
  let C := F.rankedOrdinary z ok
  let G : NamedForestInventory hd n := C.inventory
  change G=F
  have hs : (G.root,G.tip,G.table,fun i ↦ (G.marks i).val)=(F.root,F.tip,F.table,fun i ↦ (F.marks i).val) :=
    eq_of_heq (Sigma.mk.inj_iff.mp (F.rankedOrdinary_rows z ok)).2
  simp only [Prod.mk.injEq] at hs
  apply NamedForestInventory.ext_data (A := G) (B := F) _ hs.1 hs.2.1 (congrFun hs.2.2.1) (congrFun hs.2.2.2)
  ext i j; rw [←G.neighbour_mem,←F.neighbour_mem,hs.2.2.1]

/-- Intrinsic ordinary charts for the original endpoint sites and legal
physical inventories are in bijection, including forests with empty
joining boundary. -/
def forestChartEquiv (hd : 2≤d) (z : Site d) :
    RankedForestChart hd 0 z ≃ {q : (m : ℕ) × NamedForestInventory hd m // formalPlacement hd z q.2.root q.2.tip q.2.table} where
  toFun C := ⟨⟨C.count,C.inventory⟩,C.actual_placement⟩
  invFun q := q.val.2.rankedOrdinary z q.property
  left_inv := RankedForestChart.inventory_reroot
  right_inv := by
    rintro ⟨⟨n,F⟩,ok⟩
    exact Subtype.ext (congrArg (Sigma.mk n) (F.reroot_inventory z ok))

end BRW.Simplified.Dimer
