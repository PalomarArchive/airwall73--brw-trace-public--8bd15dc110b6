module

public import BRW.MergedColonyDensity
public import BRW.SimplifiedDimerAddressLaw
public import BRW.SimplifiedDimerGraphPairing

@[expose] public section

/-! Equation (7.5) on every named inventory, before any path edge
is chosen. In particular it covers an endpoint in the root colony. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped Classical ENNReal
namespace BRW.Merged.Ports
open Simplified Simplified.Dimer
variable {d n : ℕ} [NeZero d] {hd : 2 ≤ d} {z : Site d}

theorem starts (C : RankedChart hd) : C.shape.startsAt hd 0 := by
  have h := C.entered
  generalize C.shape = S at h ⊢
  cases S with
  | vacant => trivial
  | colony _ _ _ _ => exact h.1.symm

theorem product (p : CriticalOffspring) (hz : z ≠ 0)
    (T : NamedTreeInventory hd n)
    (root : ((tablePort hd (T.table T.root) n).inside,(tablePort hd (T.table T.root) n).outside) =
      (0,(formalRootPort hd).outside))
    (tip : ((tablePort hd (T.table T.tip) (n+1)).inside,
      (tablePort hd (T.table T.tip) (n+1)).outside) = (z,z+dirVec (formalExitDir hd)))
    {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd)))
        ((T.chart root).addressEvent B) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {a | StrictMono a}) *
        (2*(d:ℝ≥0∞)*∏ i, markedFactor p hd (T.table i) (T.marks i).val) := by
  let C := T.chart root
  let b := T.build T.root
  let e := b.nodes.trans T.rootBelowEquiv
  have ix (i : Fin n) : (b.nodes (e.symm i)).val = i := e.apply_symm_apply i
  have hb : C.shape.gapBond hd (0,0) C.gap = (z,z+dirVec (formalExitDir hd)) :=
    (b.bond C.gap (0,0)).trans tip
  have ht (i : Fin n) : C.shape.tableAt (C.order i) = T.table i :=
    (b.tables (e.symm i)).trans (congrArg T.table (ix i))
  have hm (i : Fin n) : C.shape.marksAt (C.order i) = (T.marks i).val :=
    (b.marked (e.symm i)).trans (congrArg (fun k ↦ (T.marks k).val) (ix i))
  have hB' : MeasurableSet (B : Set (Fin C.count → Name)) := hB
  rw [C.address_probability p (endpointMeasure p z) hB',
    marked_shape p C.shape C.normal C.consistent C.gap C.only_gap _ hz (starts C) hb C.order hB']
  let _ : Fintype C.shape.Nodes := Fintype.ofFinite _
  have he : C.shape.mass p hd = ∏ i, markedFactor p hd (T.table i) (T.marks i).val := by
    rw [(C.shape.node_products p hd).1,← C.order.prod_comp
      (fun i ↦ markedFactor p hd (C.shape.tableAt i) (C.shape.marksAt i))]
    exact Finset.prod_congr (rfl : (Finset.univ : Finset (Fin n)) = _) (fun i _ ↦
      congrArg₂ (markedFactor p hd) (ht i) (hm i))
  rw [he]
  rfl

end BRW.Merged.Ports
