module

public import BRW.ProofCuttingIdentity
public import BRW.EternalReroot
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Probability.Kernel.MeasurableLIntegral
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! Descent of the leaf score and the final application of the Palm identity. -/

noncomputable section

open MeasureTheory ProbabilityTheory LatticeProb
open scoped Classical ENNReal BigOperators

namespace BRW.Cut

variable [ambientStar : StarDimension]

open BRW.Cut (atLeafFacing Forest.markedPair Forest.reconnectedScore Forest.toSlots)
open private measurable_pointedCode Forest.markedLeaves_incidences Forest.facingLeaves_terminals
  Forest.adjacent_symm Forest.measurableSet_facingPair_draw Forest.measurable_toSlots
  Forest.listed_toSlots SpatialCutPrefix.proper_prefix_mem_steps from BRW.ProofCuttingIdentity

namespace Forest

def vertices (G : Forest) : Set Vertex :=
  {v | match v with
    | .inl w => w ∈ ordinaryTree G.ordinary.1
    | .inr a => a ∈ G.eternal.vertices}

private theorem star_vertex {G : Forest} {v : Vertex} (h : G.isStar v) :
    v ∈ G.vertices := by
  cases v <;> exact h.1

private theorem adjacent_vertices {G : Forest} {v w : Vertex} (h : G.adjacent v w) :
    v ∈ G.vertices ∧ w ∈ G.vertices := by
  obtain v | v := v <;> obtain w | w := w
  · rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨h.2.2, h.2.1⟩
    · exact ⟨h.2.1, h.2.2⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨h.1, h.2.1⟩

/-- The near component retains its plane addresses. The far component can
use any equivalent addresses on its actual vertices. -/
structure Relabel (G H : Forest) where
  nearTree : (ordinaryTree G.ordinary.1 : Set (List ℕ)) = ordinaryTree H.ordinary.1
  nearSite : ∀ w ∈ ordinaryTree G.ordinary.1, position 0 H.ordinary.2 w = position 0 G.ordinary.2 w
  far : G.eternal.vertices ≃ H.eternal.vertices
  farSite : ∀ v, H.eternal.site (far v).val = G.eternal.site v.val
  farAdj : ∀ v w : G.eternal.vertices, G.eternal.graph.Adj v.val w.val ↔
    H.eternal.graph.Adj (far v).val (far w).val

namespace Relabel

variable {G H : Forest} (e : Relabel G H)

private def symm : Relabel H G where
  nearTree := e.nearTree.symm
  nearSite w hw := (e.nearSite w ((Set.ext_iff.mp e.nearTree w).mpr hw)).symm
  far := e.far.symm
  farSite v := by simpa only [Equiv.apply_symm_apply] using (e.farSite (e.far.symm v)).symm
  farAdj v w := by
    simpa only [Equiv.apply_symm_apply] using (e.farAdj (e.far.symm v) (e.far.symm w)).symm

private def address (a : Address) : Address :=
  if h : a ∈ G.eternal.vertices then (e.far ⟨a, h⟩).val else a

private def vertex : Vertex → Vertex := Sum.map id e.address

private theorem address_of_mem {a : Address} (h : a ∈ G.eternal.vertices) :
    e.address a = (e.far ⟨a, h⟩).val := dite_eq_left h

@[simp] private theorem vertex_inl (w : List ℕ) : e.vertex (.inl w) = .inl w := rfl

@[simp] private theorem vertex_inr (a : Address) : e.vertex (.inr a) = .inr (e.address a) := rfl

private theorem address_mem {a : Address} (h : a ∈ G.eternal.vertices) :
    e.address a ∈ H.eternal.vertices := by
  rw [e.address_of_mem h]
  exact (e.far ⟨a, h⟩).property

private theorem vertex_mem {v : Vertex} (h : v ∈ G.vertices) : e.vertex v ∈ H.vertices := by
  cases v with
  | inl w => exact (Set.ext_iff.mp e.nearTree w).mp h
  | inr a => exact e.address_mem h

private theorem address_left_inv {a : Address} (h : a ∈ G.eternal.vertices) :
    e.symm.address (e.address a) = a := by
  rw [e.symm.address_of_mem (e.address_mem h),
    show (⟨e.address a, e.address_mem h⟩ : H.eternal.vertices) = e.far ⟨a, h⟩ from
      Subtype.ext (e.address_of_mem h)]
  exact congrArg Subtype.val (e.far.symm_apply_apply ⟨a, h⟩)

private theorem vertex_left_inv {v : Vertex} (h : v ∈ G.vertices) :
    e.symm.vertex (e.vertex v) = v := by
  cases v with
  | inl => rfl
  | inr => exact congrArg Sum.inr (e.address_left_inv h)

private theorem vertex_right_inv {v : Vertex} (h : v ∈ H.vertices) :
    e.vertex (e.symm.vertex v) = v :=
  e.symm.vertex_left_inv h

private theorem vertex_injOn : Set.InjOn e.vertex G.vertices := by
  intro v hv w hw he
  rw [← e.vertex_left_inv hv, ← e.vertex_left_inv hw, he]

private theorem site_eq {v : Vertex} (h : v ∈ G.vertices) :
    H.site (e.vertex v) = G.site v := by
  cases v with
  | inl w => exact e.nearSite w h
  | inr a =>
    change H.eternal.site (e.address a) = G.eternal.site a
    rw [e.address_of_mem h]
    exact e.farSite ⟨a, h⟩

private theorem adjacent_map {v w : Vertex} (h : G.adjacent v w) :
    H.adjacent (e.vertex v) (e.vertex w) := by
  obtain v | v := v <;> obtain w | w := w
  · simpa only [vertex_inl, adjacent, e.nearTree] using h
  · exact h
  · exact h
  · refine ⟨e.address_mem h.1, e.address_mem h.2.1, ?_⟩
    rw [e.address_of_mem h.1, e.address_of_mem h.2.1]
    exact (e.farAdj ⟨v, h.1⟩ ⟨w, h.2.1⟩).mp h.2.2

private theorem star_map {v : Vertex} (h : G.isStar v) : H.isStar (e.vertex v) := by
  cases v with
  | inl w =>
    have hw : w ∈ (ordinaryTree G.ordinary.1 : Set (List ℕ)) := h.1
    exact ⟨(Set.ext_iff.mp e.nearTree w).mp hw, e.nearTree ▸ h.2⟩
  | inr a =>
    obtain ⟨ha, b, hb, d, hd, hne, hab, had⟩ := h
    have hb' := e.adjacent_map (v := .inr a) (w := .inr b) ⟨ha, hb, hab⟩
    have hd' := e.adjacent_map (v := .inr a) (w := .inr d) ⟨ha, hd, had⟩
    refine ⟨hb'.1, e.address b, hb'.2.1, e.address d, hd'.2.1, ?_, hb'.2.2, hd'.2.2⟩
    intro he
    exact hne (Sum.inr.inj (e.vertex_injOn (x₁ := .inr b) (x₂ := .inr d) hb hd
      (congrArg Sum.inr he)))

include e in
private theorem nearLeaf_iff (w : List ℕ) :
    OrdinaryLeaf G.ordinary w ↔ OrdinaryLeaf H.ordinary w := by
  have leaf (f : OffspringField) (hw : w ∈ ordinaryTree f) :
      f w = 0 ↔ ¬ ∃ j : ℕ, w ++ [j] ∈ ordinaryTree f := by
    simp only [child_mem_ordinaryTree, hw, true_and, not_exists, not_lt]
    exact ⟨fun h j ↦ h ▸ Nat.zero_le j, fun h ↦ Nat.eq_zero_of_le_zero (h 0)⟩
  have children :
      (¬ ∃ j : ℕ, w ++ [j] ∈ (ordinaryTree G.ordinary.1 : Set (List ℕ))) ↔
      (¬ ∃ j : ℕ, w ++ [j] ∈ (ordinaryTree H.ordinary.1 : Set (List ℕ))) := by
    rw [e.nearTree]
  refine ⟨fun ⟨hne, hw, hz⟩ ↦ ?_, fun ⟨hne, hw, hz⟩ ↦ ?_⟩
  · have hw' := (Set.ext_iff.mp e.nearTree w).mp hw
    exact ⟨hne, hw', (leaf _ hw').mpr (children.mp ((leaf _ hw).mp hz))⟩
  · have hw' := (Set.ext_iff.mp e.nearTree w).mpr hw
    exact ⟨hne, hw', (leaf _ hw').mpr (children.mpr ((leaf _ hw).mp hz))⟩

private theorem farLeaf_map {a b : Address} (h : EternalLeaf G.eternal a b) :
    EternalLeaf H.eternal (e.address a) (e.address b) := by
  have hA := e.adjacent_map (v := .inr a) (w := .inr b) ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hA.1, hA.2.1, hA.2.2, fun u hu hadj ↦ ?_⟩
  have hB := e.symm.adjacent_map (v := .inr (e.address a)) (w := .inr u) ⟨hA.1, hu, hadj⟩
  have hAdj : G.eternal.graph.Adj a (e.symm.address u) := e.address_left_inv h.1 ▸ hB.2.2
  have he := h.2.2.2 _ (e.symm.address_mem hu) hAdj
  exact (Sum.inr.inj (e.vertex_right_inv (v := .inr u) hu)).symm.trans (congrArg e.address he)

private def incidence : Incidence → Incidence := Prod.map e.vertex e.vertex

private theorem incidence_left_inv {i : Incidence} (h : G.adjacent i.1 i.2) :
    e.symm.incidence (e.incidence i) = i :=
  Prod.ext (e.vertex_left_inv (adjacent_vertices h).1) (e.vertex_left_inv (adjacent_vertices h).2)

private theorem incidence_right_inv {i : Incidence} (h : H.adjacent i.1 i.2) :
    e.incidence (e.symm.incidence i) = i := e.symm.incidence_left_inv h

private theorem terminal_map {i : Incidence} (h : i ∈ G.terminals) :
    e.incidence i ∈ H.terminals :=
  ⟨e.star_map h.1, e.adjacent_map h.2⟩

private theorem terminal_site {i : Incidence} (h : i ∈ G.terminals) :
    H.site (e.incidence i).1 = G.site i.1 ∧ H.site (e.incidence i).2 = G.site i.2 :=
  ⟨e.site_eq (adjacent_vertices h.2).1, e.site_eq (adjacent_vertices h.2).2⟩

private theorem fiber_map {b : Sym2 (Site starDim)} {i : Incidence} (h : i ∈ G.terminalFiber b) :
    e.incidence i ∈ H.terminalFiber b := by
  have hs := e.terminal_site h.1
  exact ⟨e.terminal_map h.1, by rw [hs.1, hs.2]; exact h.2⟩

private theorem fiber_bijOn (b : Sym2 (Site starDim)) :
    Set.BijOn e.incidence (G.terminalFiber b) (H.terminalFiber b) :=
  ⟨fun _ h ↦ e.fiber_map h,
    fun _ hi _ hj he ↦ (e.incidence_left_inv hi.1.2).symm.trans
      ((congrArg e.symm.incidence he).trans (e.incidence_left_inv hj.1.2)),
    fun j hj ↦ ⟨e.symm.incidence j, e.symm.fiber_map hj, e.incidence_right_inv hj.1.2⟩⟩

private theorem side_map {b : Sym2 (Site starDim)} {s : Bool} {i : Incidence} (h : i ∈ G.side b s) :
    e.incidence i ∈ H.side b s := by
  refine ⟨(e.fiber_bijOn b).finite_iff_finite.mp h.1, e.fiber_map h.2.1, ?_⟩
  have hs := (e.terminal_site h.2.1.1).1
  change (if s then H.site (e.incidence i).1 = _ else H.site (e.incidence i).1 ≠ _)
  rw [hs]
  exact h.2.2

private def sideEquiv (b : Sym2 (Site starDim)) (s : Bool) : G.side b s ≃ H.side b s :=
  (show Set.BijOn e.incidence (G.side b s) (H.side b s) from
    ⟨fun _ h ↦ e.side_map h,
      fun _ hi _ hj he ↦ (e.incidence_left_inv hi.2.1.1.2).symm.trans
        ((congrArg e.symm.incidence he).trans (e.incidence_left_inv hj.2.1.1.2)),
      fun j hj ↦ ⟨e.symm.incidence j, e.symm.side_map hj, e.incidence_right_inv hj.2.1.1.2⟩⟩).equiv _

private abbrev pairEquiv (b : Sym2 (Site starDim)) : G.LocalPair b ≃ H.LocalPair b :=
  (e.sideEquiv b true).prodCongr (e.sideEquiv b false)

private theorem facing_map {i j : Incidence} (h : G.FacingLeaves i j) :
    H.FacingLeaves (e.incidence i) (e.incidence j) := by
  have ht := Forest.facingLeaves_terminals G h
  have hi := e.terminal_site ht.1
  have hj := e.terminal_site ht.2
  obtain ⟨w, a, b, rfl, rfl, hw, ha, hs, hxy, hyx⟩ := h
  exact ⟨w, e.address a, e.address b, rfl, rfl, (e.nearLeaf_iff w).mp hw,
    e.farLeaf_map ha, e.star_map hs, hi.1.trans (hxy.trans hj.2.symm),
    hi.2.trans (hyx.trans hj.1.symm)⟩

private def facingPair (p : G.FacingPair) : H.FacingPair :=
  ⟨⟨p.val.1, e.pairEquiv p.val.1 p.val.2⟩,
    p.property.elim (fun h ↦ Or.inl (e.facing_map h)) (fun h ↦ Or.inr (e.facing_map h))⟩

private theorem marks_map {p : G.FacingPair} {w : List ℕ} {a : Address} (h : G.marksLeaves p w a) :
    H.marksLeaves (e.facingPair p) w (e.address a) := by
  rcases h with h | h
  · exact Or.inl ⟨congrArg e.vertex h.1, congrArg e.vertex h.2⟩
  · exact Or.inr ⟨congrArg e.vertex h.1, congrArg e.vertex h.2⟩

private def draw (M : G.Draw) : H.Draw :=
  fun b ↦ (e.pairEquiv b).finsetCongr (M b)

private theorem measurable_draw : Measurable e.draw :=
  Measurable.of_eval fun b ↦ (measurable_of_countable (e.pairEquiv b).finsetCongr).comp
    (measurable_pi_apply b)

private theorem draw_true : e.draw G.truePairs = H.truePairs := by
  funext b
  ext q
  obtain ⟨p, rfl⟩ := (e.pairEquiv b).surjective q
  change e.pairEquiv b p ∈ (G.truePairs b).map (e.pairEquiv b).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [truePairs, Finset.mem_filter, Finset.mem_univ, true_and]
  change p.1.val.swap = p.2.val ↔ e.incidence p.1.val.swap = e.incidence p.2.val
  refine ⟨congrArg e.incidence, fun h ↦ ?_⟩
  have h₁ : G.adjacent p.1.val.swap.1 p.1.val.swap.2 :=
    Forest.adjacent_symm G p.1.property.2.1.1.2
  have h₂ := e.incidence_left_inv p.2.property.2.1.1.2
  exact (e.incidence_left_inv h₁).symm.trans ((congrArg e.symm.incidence h).trans h₂)

private def markedTruth (p : G.FacingPair) : G.Draw :=
  Function.update G.truePairs p.val.1 (insert p.val.2 (G.truePairs p.val.1))

private theorem markedTruth_matching (p : G.FacingPair) (b : Sym2 (Site starDim)) :
    Shearer.IsMatching (markedTruth p b) := by
  by_cases hb : b = p.val.1
  · subst b
    simpa only [markedTruth, Function.update_self] using (G.facingPair_new_matching p).2
  · simpa only [markedTruth, Function.update_of_ne hb] using G.truePairs_matching b

private theorem draw_markedTruth (p : G.FacingPair) :
    e.draw (markedTruth p) = markedTruth (e.facingPair p) := by
  funext b
  have h := congrFun e.draw_true b
  change (e.pairEquiv b).finsetCongr (G.truePairs b) = H.truePairs b at h
  have hb₀ : (e.facingPair p).val.1 = p.val.1 := rfl
  by_cases hb : b = p.val.1
  · subst b
    change (e.pairEquiv p.val.1).finsetCongr
      (Function.update G.truePairs p.val.1 (insert p.val.2 (G.truePairs p.val.1)) p.val.1) =
      Function.update H.truePairs p.val.1
        (insert (e.pairEquiv p.val.1 p.val.2) (H.truePairs p.val.1)) p.val.1
    simp only [Function.update_self, Equiv.finsetCongr_apply, Finset.map_insert]
    exact congrArg (insert (e.pairEquiv p.val.1 p.val.2)) h
  · simpa only [draw, markedTruth, Function.update_of_ne hb,
      Function.update_of_ne (show b ≠ (e.facingPair p).val.1 from hb)] using h

private abbrev NameIndex := Vertex ⊕ Incidence

private def usesName (G : Forest) : NameIndex → Prop
  | .inl v => v ∈ G.vertices
  | .inr i => G.adjacent i.1 i.2

private def index (i : NameIndex) : NameIndex := Sum.map e.vertex e.incidence i

private theorem index_mem {i : NameIndex} (h : usesName G i) : usesName H (e.index i) := by
  cases i with
  | inl v => exact e.vertex_mem h
  | inr j => exact e.adjacent_map h

private theorem index_left_inv {i : NameIndex} (h : usesName G i) :
    e.symm.index (e.index i) = i := by
  cases i with
  | inl v => exact congrArg Sum.inl (e.vertex_left_inv h)
  | inr j => exact congrArg Sum.inr (e.incidence_left_inv h)

/-- Use the source labels for all names read by the observation and
independent labels for the unused coordinates of the target. -/
private def targetIndex (i : NameIndex) : NameIndex ⊕ NameIndex :=
  if usesName H i then .inl (e.symm.index i) else .inr i

private theorem targetIndex_injective : Function.Injective e.targetIndex := by
  intro i j h
  by_cases hi : usesName H i <;> by_cases hj : usesName H j <;>
    simp only [targetIndex, hi, hj, ite_true, ite_false,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [← e.symm.index_left_inv hi, ← e.symm.index_left_inv hj, h]
  · exact h

private def sourceNames (f : (NameIndex ⊕ NameIndex) → Name) : ForestNames := f ∘ Sum.inl

private def targetNames (f : (NameIndex ⊕ NameIndex) → Name) : ForestNames := f ∘ e.targetIndex

private theorem name_eq (f : (NameIndex ⊕ NameIndex) → Name) {i : NameIndex} (h : usesName G i) :
    e.targetNames f (e.index i) = sourceNames f i := by
  simp only [targetNames, Function.comp_apply, targetIndex, ite_eq_left (e.index_mem h),
    e.index_left_inv h, sourceNames]

private theorem record_eq (f : (NameIndex ⊕ NameIndex) → Name)
    {i : Incidence} (hi : i ∈ G.terminals) :
    H.record (e.targetNames f) (e.incidence i) = G.record (sourceNames f) i := by
  have hs := e.terminal_site hi
  rw [record, record, NamedTerminal.mk.injEq]
  exact ⟨e.name_eq f (i := .inr i) hi.2,
    e.name_eq f (i := .inl i.1) (adjacent_vertices hi.2).1, hs.1, hs.2⟩

private theorem observe_eq (f : (NameIndex ⊕ NameIndex) → Name) (M : G.Draw) :
    H.observe (e.targetNames f) (e.draw M) = G.observe (sourceNames f) M := by
  rw [observe, observe, Observations.mk.injEq]
  refine ⟨?_, ?_, e.name_eq f (i := .inl (.inl [])) (root_mem_ordinaryTree _), ?_⟩
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ : ∃ w, G.isStar w ∧ e.vertex w = v :=
        ⟨e.symm.vertex v, e.symm.star_map hv, e.vertex_right_inv (star_vertex hv)⟩
      exact ⟨w, hw, Prod.ext (e.name_eq f (i := .inl w) (star_vertex hw)).symm
        (e.site_eq (star_vertex hw)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.vertex v, e.star_map hv, Prod.ext (e.name_eq f (i := .inl v) (star_vertex hv))
        (e.site_eq (star_vertex hv))⟩
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j, j ∈ G.terminals ∧ e.incidence j = i :=
        ⟨e.symm.incidence i, e.symm.terminal_map hi, e.incidence_right_inv hi.2⟩
      exact ⟨j, hj, (e.record_eq f hj).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.incidence i, e.terminal_map hi, e.record_eq f hi⟩
  · ext x
    have hrecord (b : Sym2 (Site starDim)) (q : G.LocalPair b) :
        (H.record (e.targetNames f) (e.pairEquiv b q).1.val,
          H.record (e.targetNames f) (e.pairEquiv b q).2.val) =
        (G.record (sourceNames f) q.1.val, G.record (sourceNames f) q.2.val) :=
      Prod.ext (e.record_eq f q.1.property.2.1.1) (e.record_eq f q.2.property.2.1.1)
    constructor
    · rintro ⟨b, q, hq, rfl⟩
      change q ∈ (M b).map (e.pairEquiv b).toEmbedding at hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨b, p, hp, hrecord b p⟩
    · rintro ⟨b, q, hq, rfl⟩
      exact ⟨b, e.pairEquiv b q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, (hrecord b q).symm⟩

private theorem ordinarySide_eq (f : (NameIndex ⊕ NameIndex) → Name) :
    H.ordinarySide (e.targetNames f) = G.ordinarySide (sourceNames f) := by
  ext n
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' := e.symm.star_map (v := .inl w) hw
    exact ⟨w, hw', (e.name_eq f (i := .inl (.inl w)) (star_vertex hw')).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, e.star_map (v := .inl w) hw,
      e.name_eq f (i := .inl (.inl w)) (star_vertex (v := .inl w) hw)⟩

private theorem reconnectedScore_eq (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    (p : G.FacingPair) :
    Forest.reconnectedScore H Φ (e.facingPair p) = Forest.reconnectedScore G Φ p := by
  let μ := Shearer.independentCompletions (markedTruth p)
  let : IsProbabilityMeasure μ :=
    Shearer.independentCompletions_probability _ (markedTruth_matching p)
  let σ := (nameLaw (NameIndex ⊕ NameIndex)).prod μ
  have hs : MeasurePreserving sourceNames (nameLaw (NameIndex ⊕ NameIndex)) (nameLaw NameIndex) :=
    ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i),
      Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective⟩
  have ht : MeasurePreserving e.targetNames (nameLaw (NameIndex ⊕ NameIndex)) (nameLaw NameIndex) :=
    ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (e.targetIndex i),
      Measure.map_infinitePi_infinitePi_of_inj e.targetIndex_injective⟩
  have hμ : μ.map e.draw = Shearer.independentCompletions (markedTruth (e.facingPair p)) := by
    rw [← e.draw_markedTruth p]
    exact independentCompletions_relabel (fun b ↦ e.sideEquiv b true)
      (fun b ↦ e.sideEquiv b false) _ (markedTruth_matching p)
  have hs' : σ.map (Prod.map sourceNames id) = G.reconnectedRandomization p := by
    rw [← Measure.map_prod_map _ _ hs.measurable measurable_id, hs.map_eq, Measure.map_id]
    rfl
  have ht' : σ.map (Prod.map e.targetNames e.draw) =
      H.reconnectedRandomization (e.facingPair p) := by
    rw [← Measure.map_prod_map _ _ ht.measurable e.measurable_draw, ht.map_eq, hμ]
    rfl
  rw [Forest.reconnectedScore, Forest.reconnectedScore, ← ht', ← hs',
    lintegral_map (H.measurable_facingPair_test (e.facingPair p) hΦ)
      (ht.measurable.prodMap e.measurable_draw),
    lintegral_map (G.measurable_facingPair_test p hΦ) (hs.measurable.prodMap measurable_id)]
  apply lintegral_congr
  intro z
  change Φ ⟨H.observe (e.targetNames z.1) (e.draw z.2), H.ordinarySide (e.targetNames z.1),
    Forest.markedPair H (e.facingPair p) (e.targetNames z.1)⟩ =
    Φ ⟨G.observe (sourceNames z.1) z.2, G.ordinarySide (sourceNames z.1),
      Forest.markedPair G p (sourceNames z.1)⟩
  rw [e.observe_eq, e.ordinarySide_eq]
  exact congrArg (fun edge ↦ Φ ⟨G.observe (sourceNames z.1) z.2, G.ordinarySide (sourceNames z.1), edge⟩)
    (Prod.ext (e.record_eq z.1 p.val.2.1.property.2.1.1) (e.record_eq z.1 p.val.2.2.property.2.1.1))

private theorem leafScore_eq (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    (w : List ℕ) {a : Address} (ha : a ∈ G.eternal.vertices) :
    H.leafScore Φ w (e.address a) = G.leafScore Φ w a := by
  by_cases h : ∃ p : G.FacingPair, G.marksLeaves p w a
  · obtain ⟨p, hp⟩ := h
    rw [G.leafScore_eq_of_marksLeaves Φ hp, H.leafScore_eq_of_marksLeaves Φ (e.marks_map hp)]
    exact e.reconnectedScore_eq Φ hΦ p
  · have h' (p : H.FacingPair) : ¬H.marksLeaves p w (e.address a) := by
      intro hp
      exact h ⟨e.symm.facingPair p, e.address_left_inv ha ▸ e.symm.marks_map hp⟩
    have hz (p : G.FacingPair) : ¬G.marksLeaves p w a := fun hp ↦ h ⟨p, hp⟩
    simp only [leafScore, h', hz, ite_false, tsum_zero]

end Relabel

section Measurability

private def treeCode (T : SpatialTree starDim) :=
  (T.vertices, {p : Address × Address | T.graph.Adj p.1 p.2}, T.site)

private theorem measurable_treeCode : Measurable treeCode := comap_measurable _

private theorem measurable_vertex_mem (a : Address) :
    Measurable (fun T : SpatialTree starDim ↦ a ∈ T.vertices) :=
  measurable_set_iff.mp measurable_treeCode.fst a

private theorem measurable_graph_adj (a b : Address) :
    Measurable (fun T : SpatialTree starDim ↦ T.graph.Adj a b) :=
  measurable_set_iff.mp measurable_treeCode.snd.fst (a, b)

private theorem measurable_site (t : OrdinarySample) (v : Vertex) :
    Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).site v) := by
  cases v with
  | inl w => exact (measurable_const : Measurable (fun _ : SpatialTree starDim ↦ position 0 t.2 w))
  | inr a => exact (measurable_pi_apply a).comp measurable_treeCode.snd.snd

private theorem measurable_star (t : OrdinarySample) (v : Vertex) :
    Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).isStar v) := by
  cases v with
  | inl w => exact (measurable_const : Measurable (fun _ : SpatialTree starDim ↦
      w ∈ ordinaryTree t.1 ∧ IsStar (ordinaryTree t.1) w))
  | inr a =>
    exact (measurable_vertex_mem a).and (.exists fun b : Address ↦
      (measurable_vertex_mem b).and (.exists fun c : Address ↦
        (measurable_vertex_mem c).and (measurable_const.and
          ((measurable_graph_adj a b).and (measurable_graph_adj a c)))))

private theorem measurable_adjacent (t : OrdinarySample) (u v : Vertex) :
    Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).adjacent u v) := by
  obtain u | a := u <;> obtain v | b := v
  · exact (measurable_const : Measurable (fun _ : SpatialTree starDim ↦
      (IsTreeEdge (ordinaryTree t.1) v ∧ v.dropLast = u) ∨
      (IsTreeEdge (ordinaryTree t.1) u ∧ u.dropLast = v)))
  · exact (measurable_const : Measurable (fun _ : SpatialTree starDim ↦ False))
  · exact (measurable_const : Measurable (fun _ : SpatialTree starDim ↦ False))
  · exact (measurable_vertex_mem a).and ((measurable_vertex_mem b).and (measurable_graph_adj a b))

private theorem measurable_leaf (a b : Address) :
    Measurable (fun T : SpatialTree starDim ↦ EternalLeaf T a b) :=
  (measurable_vertex_mem a).and ((measurable_vertex_mem b).and ((measurable_graph_adj a b).and
    (.forall fun u : Address ↦
      (measurable_vertex_mem u).imp ((measurable_graph_adj a u).imp measurable_const))))

private theorem measurable_terminal (t : OrdinarySample) (i : Incidence) :
    Measurable (fun T : SpatialTree starDim ↦ i ∈ (Forest.mk t T).terminals) :=
  (measurable_star t i.1).and (measurable_adjacent t i.1 i.2)

private theorem measurable_fiber (t : OrdinarySample) (b : Sym2 (Site starDim)) (i : Incidence) :
    Measurable (fun T : SpatialTree starDim ↦ i ∈ (Forest.mk t T).terminalFiber b) :=
  (measurable_terminal t i).and
    ((measurable_of_countable fun xy : Site starDim × Site starDim ↦ s(xy.1, xy.2) = b).comp
      ((measurable_site t i.1).prodMk (measurable_site t i.2)))

private theorem measurable_fiber_finite (t : OrdinarySample) (b : Sym2 (Site starDim)) :
    Measurable (fun T : SpatialTree starDim ↦ ((Forest.mk t T).terminalFiber b).Finite) := by
  have h (T : SpatialTree starDim) :
      ((Forest.mk t T).terminalFiber b).Finite ↔ ∃ s : Finset Incidence,
        ∀ i, i ∈ (Forest.mk t T).terminalFiber b → i ∈ s := by
    exact ⟨fun h ↦ ⟨h.toFinset, fun _ hi ↦ h.mem_toFinset.mpr hi⟩,
      fun ⟨s, hs⟩ ↦ s.finite_toSet.subset hs⟩
  simp only [h]
  exact .exists fun s : Finset Incidence ↦
    .forall fun i : Incidence ↦ (measurable_fiber t b i).imp measurable_const

private theorem measurable_side (t : OrdinarySample) (b : Sym2 (Site starDim)) (l : Bool) (i : Incidence) :
    Measurable (fun T : SpatialTree starDim ↦ i ∈ (Forest.mk t T).side b l) := by
  have hs : Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).site i.1 = (bondEnds b).1) :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_site t i.1) measurable_const)
  refine (measurable_fiber_finite t b).and ((measurable_fiber t b i).and ?_)
  cases l
  · exact hs.not
  · exact hs

private theorem measurable_facing (t : OrdinarySample) (i j : Incidence) :
    Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).FacingLeaves i j) := by
  have hsite (u v : Vertex) :
      Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).site u = (Forest.mk t T).site v) :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_site t u) (measurable_site t v))
  refine .exists fun w : List ℕ ↦ .exists fun a : Address ↦ .exists fun v : Address ↦ ?_
  have hw : Measurable (fun _ : SpatialTree starDim ↦ OrdinaryLeaf t w) := measurable_const
  exact measurable_const.and (measurable_const.and (hw.and ((measurable_leaf a v).and
    ((measurable_star t (.inr v)).and ((hsite i.1 j.2).and (hsite i.2 j.1))))))

abbrev Bond := Sym2 (Site starDim)
abbrev RawPair := Incidence × Incidence
abbrev RawCandidate := Bond × RawPair
private abbrev RawDraw := Bond → Finset RawPair

private def rawCandidate (G : Forest) (p : G.FacingPair) : RawCandidate :=
  (p.val.1, (p.val.2.1.val, p.val.2.2.val))

private def validCandidate (G : Forest) (q : RawCandidate) : Prop :=
  q.2.1 ∈ G.side q.1 true ∧ q.2.2 ∈ G.side q.1 false ∧
    (G.FacingLeaves q.2.1 q.2.2 ∨ G.FacingLeaves q.2.2 q.2.1)

private def candidateEquiv (G : Forest) : G.FacingPair ≃ {q : RawCandidate // validCandidate G q} where
  toFun p := ⟨rawCandidate G p, p.val.2.1.property, p.val.2.2.property, p.property⟩
  invFun q := ⟨⟨q.val.1, ⟨q.val.2.1, q.property.1⟩, ⟨q.val.2.2, q.property.2.1⟩⟩, q.property.2.2⟩
  left_inv := by rintro ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _⟩; rfl

private theorem measurableSet_validCandidate (t : OrdinarySample) (q : RawCandidate) :
    MeasurableSet {T : SpatialTree starDim | validCandidate (Forest.mk t T) q} :=
  measurableSet_setOfPred.mpr ((measurable_side t q.1 true q.2.1).and
    ((measurable_side t q.1 false q.2.2).and
      ((measurable_facing t q.2.1 q.2.2).or (measurable_facing t q.2.2 q.2.1))))

abbrev FiniteIncidences := {s : Set Incidence // s.Finite}

local instance incidenceSetSpace : MeasurableSpace FiniteIncidences := ⊤
local instance incidenceSetDiscrete : DiscreteMeasurableSpace FiniteIncidences := ⟨fun _ ↦ trivial⟩

private instance finiteIncidencesCountable : Countable FiniteIncidences :=
  Function.Injective.countable (f := fun s : FiniteIncidences ↦ s.property.toFinset) (fun s t h ↦
    Subtype.ext (s.property.coe_toFinset.symm.trans
      ((congrArg (fun f : Finset Incidence ↦ (f : Set Incidence)) h).trans t.property.coe_toFinset)))

private def sideCode (G : Forest) (b : Bond) (l : Bool) : FiniteIncidences :=
  ⟨G.side b l, G.finite_side b l⟩

private theorem measurable_sideCode (t : OrdinarySample) (b : Bond) (l : Bool) :
    Measurable (fun T : SpatialTree starDim ↦ sideCode (Forest.mk t T) b l) := by
  have h (s : FiniteIncidences) :
      MeasurableSet {T : SpatialTree starDim | sideCode (Forest.mk t T) b l = s} := by
    have he (T : SpatialTree starDim) :
        sideCode (Forest.mk t T) b l = s ↔
          ∀ i, i ∈ (Forest.mk t T).side b l ↔ i ∈ s.val :=
      ⟨fun h i ↦ Set.ext_iff.mp (congrArg Subtype.val h) i, fun h ↦ Subtype.ext (Set.ext h)⟩
    apply measurableSet_setOfPred.mpr
    simp only [he]
    exact .forall fun i : Incidence ↦ (measurable_side t b l i).iff measurable_const
  intro S _
  have he : (fun T : SpatialTree starDim ↦ sideCode (Forest.mk t T) b l) ⁻¹' S =
      ⋃ s : S, {T : SpatialTree starDim | sideCode (Forest.mk t T) b l = s.val} := by
    ext T
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨s, he⟩ ↦ he.symm ▸ s.property⟩
  rw [he]
  exact .iUnion fun s ↦ h s

private def pairEmbedding (L R : Set Incidence) : L × R ↪ RawPair where
  toFun p := (p.1.val, p.2.val)
  inj' _ _ h := Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private def encodeDraw (G : Forest) (M : G.Draw) : RawDraw :=
  fun b ↦ (M b).map (pairEmbedding (G.side b true) (G.side b false))

private theorem measurable_encodeDraw (G : Forest) : Measurable (encodeDraw G) :=
  Measurable.of_eval fun b ↦ (measurable_of_countable
    (Finset.map (pairEmbedding (G.side b true) (G.side b false)))).comp (measurable_pi_apply b)

/-- With fixed side sets the reconnected bond law is a function of finite
data. Its draws are recorded as finite sets of pairs of ambient incidences. -/
private def rawBondLaw (q : RawCandidate) (b : Bond) (s : FiniteIncidences × FiniteIncidences) :
    Measure (Finset RawPair) :=
  let : Fintype s.1.val := s.1.property.fintype
  let : Fintype s.2.val := s.2.property.fintype
  let m : Finset (s.1.val × s.2.val) := Finset.univ.filter fun p ↦
    p.1.val.swap = p.2.val ∨ b = q.1 ∧ (p.1.val, p.2.val) = q.2
  (Shearer.conditionedLaw m).map (Finset.map (pairEmbedding s.1.val s.2.val))

private def rawCompletion (G : Forest) (q : RawCandidate) : Measure RawDraw :=
  Measure.infinitePi fun b ↦ rawBondLaw q b (sideCode G b true, sideCode G b false)

private theorem rawBondLaw_eq (G : Forest) (p : G.FacingPair) (b : Bond) :
    rawBondLaw (rawCandidate G p) b (sideCode G b true, sideCode G b false) =
      (Shearer.conditionedLaw (Relabel.markedTruth p b)).map
        (Finset.map (pairEmbedding (G.side b true) (G.side b false))) := by
  unfold rawBondLaw
  have he : (Finset.univ.filter fun q : G.LocalPair b ↦
      q.1.val.swap = q.2.val ∨ b = p.val.1 ∧ (q.1.val, q.2.val) = (rawCandidate G p).2) =
      Relabel.markedTruth p b := by
    ext q
    by_cases hb : b = p.val.1
    · subst b
      simp only [Relabel.markedTruth, Function.update_self, Finset.mem_insert, truePairs,
        Finset.mem_filter, Finset.mem_univ, true_and, rawCandidate, Prod.mk.injEq]
      exact (or_congr Iff.rfl (Iff.intro (fun h ↦ Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
        (fun h ↦ ⟨congrArg (fun r : G.LocalPair p.val.1 ↦ r.1.val) h,
          congrArg (fun r : G.LocalPair p.val.1 ↦ r.2.val) h⟩))).trans or_comm
    · simp [Relabel.markedTruth, truePairs, hb]
  exact congrArg (fun m : Finset (G.LocalPair b) ↦ (Shearer.conditionedLaw m).map
    (Finset.map (pairEmbedding (G.side b true) (G.side b false)))) he

private theorem rawCompletion_eq (G : Forest) (p : G.FacingPair) :
    (Shearer.independentCompletions (Relabel.markedTruth p)).map (encodeDraw G) =
      rawCompletion G (rawCandidate G p) := by
  let (b : Bond) : IsProbabilityMeasure (Shearer.conditionedLaw (Relabel.markedTruth p b)) :=
    Shearer.conditionedLaw_probability _ (Relabel.markedTruth_matching p b)
  unfold Shearer.independentCompletions encodeDraw rawCompletion
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  simp only [rawBondLaw_eq]

private theorem measurable_infinitePi {X : Type*} [MeasurableSpace X]
    (law : X → Bond → Measure (Finset RawPair)) [∀ x b, IsProbabilityMeasure (law x b)]
    (h : ∀ b, Measurable (fun x ↦ law x b)) :
    Measurable (fun x ↦ Measure.infinitePi (law x)) := by
  let C : Bond → Set (Set (Finset RawPair)) := fun _ ↦ {s | MeasurableSet s}
  have hgen : (inferInstance : MeasurableSpace RawDraw) = .generateFrom (squareCylinders C) :=
    generateFrom_squareCylinders.symm
  have hpi : IsPiSystem (squareCylinders C) := by
    apply isPiSystem_squareCylinders
    · exact fun _ ↦ MeasurableSpace.isPiSystem_measurableSet
    · intro b
      change MeasurableSet (Set.univ : Set (Finset RawPair))
      exact MeasurableSet.univ
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have ht' : ∀ b, MeasurableSet (t b) := fun b ↦ ht b (Set.mem_univ b)
  simp only [Measure.infinitePi_pi _ (fun b _ ↦ ht' b)]
  exact Finset.measurable_fun_prod _ fun b _ ↦ (Measure.measurable_coe (ht' b)).comp (h b)

local instance finalNamedTerminalSpace : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance
local instance finalVertexEncodable : Encodable Vertex := Encodable.ofCountable Vertex
local instance finalIncidenceEncodable : Encodable Incidence := Encodable.ofCountable Incidence
local instance finalCandidateEncodable : Encodable RawCandidate := Encodable.ofCountable RawCandidate

private def rawTestCode (G : Forest) (q : RawCandidate) (z : ForestNames × RawDraw) : TestCode :=
  (Forest.toSlots G.isStar (fun v ↦ (z.1 (.inl v), G.site v)),
    Forest.toSlots (· ∈ G.terminals) (G.record z.1),
    z.1 (.inl (.inl [])),
    Forest.toSlots (fun p : RawCandidate ↦ p.2 ∈ z.2 p.1)
      (fun p ↦ (G.record z.1 p.2.1, G.record z.1 p.2.2)),
    Forest.toSlots (fun w : List ℕ ↦ G.isStar (.inl w)) (fun w ↦ z.1 (.inl (.inl w))),
    (G.record z.1 q.2.1, G.record z.1 q.2.2))

private theorem measurable_rawTestCode (t : OrdinarySample) (q : RawCandidate) :
    Measurable (fun z : SpatialTree starDim × (ForestNames × RawDraw) ↦
      rawTestCode (Forest.mk t z.1) q z.2) := by
  let X := SpatialTree starDim × (ForestNames × RawDraw)
  let G (z : X) := Forest.mk t z.1
  have hn (i : Vertex ⊕ Incidence) : Measurable (fun z : X ↦ z.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hs (v : Vertex) : Measurable (fun z : X ↦ (G z).site v) :=
    (measurable_site t v).comp measurable_fst
  have hstar (v : Vertex) : MeasurableSet {z : X | (G z).isStar v} :=
    (measurableSet_setOfPred.mpr (measurable_star t v)).preimage measurable_fst
  have hr (i : Incidence) : Measurable (fun z : X ↦ (G z).record z.2.1 i) :=
    measurable_comap_iff.mpr ((hn (.inr i)).prodMk ((hn (.inl i.1)).prodMk
      ((hs i.1).prodMk (hs i.2))))
  unfold rawTestCode
  exact (Forest.measurable_toSlots hstar (fun v ↦ (hn (.inl v)).prodMk (hs v))).prodMk
    ((Forest.measurable_toSlots
      (fun i ↦ (measurableSet_setOfPred.mpr (measurable_terminal t i)).preimage measurable_fst) hr).prodMk
    ((hn (.inl (.inl []))).prodMk
    ((Forest.measurable_toSlots (fun p : RawCandidate ↦
      ((measurable_pi_apply p.1).comp measurable_snd.snd) (measurableSet_mem_finset p.2))
      (fun p ↦ (hr p.2.1).prodMk (hr p.2.2))).prodMk
    ((Forest.measurable_toSlots (fun w : List ℕ ↦ hstar (.inl w)) (fun w ↦ hn (.inl (.inl w)))).prodMk
      ((hr q.2.1).prodMk (hr q.2.2))))))

private theorem decode_rawTestCode (G : Forest) (p : G.FacingPair) (f : ForestNames) (M : G.Draw) :
    decodeTest (rawTestCode G (rawCandidate G p) (f, encodeDraw G M)) =
      ⟨G.observe f M, G.ordinarySide f, Forest.markedPair G p f⟩ := by
  unfold rawTestCode
  change TestInput.mk (Observations.mk _ _ _ _) _ _ = TestInput.mk (Observations.mk _ _ _ _) _ _
  rw [TestInput.mk.injEq, Observations.mk.injEq]
  refine ⟨⟨?_, ?_, rfl, ?_⟩, ?_, rfl⟩
  · ext x
    exact (Forest.listed_toSlots _ _ x).trans (by simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm])
  · ext x
    exact (Forest.listed_toSlots _ _ x).trans (by simp only [Set.mem_image, eq_comm])
  · ext x
    refine (Forest.listed_toSlots _ _ x).trans ?_
    constructor
    · rintro ⟨⟨b, q⟩, hq, he⟩
      change q ∈ (M b).map (pairEmbedding (G.side b true) (G.side b false)) at hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact ⟨b, r, hr, he⟩
    · rintro ⟨b, q, hq, rfl⟩
      exact ⟨(b, (q.1.val, q.2.val)), Finset.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩
  · ext x
    exact (Forest.listed_toSlots _ _ x).trans
      (by simp only [ordinarySide, Set.mem_image, Set.mem_ofPred_eq, eq_comm])

private theorem measurable_candidateScore (t : OrdinarySample) (q : RawCandidate)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (fun T : {T : SpatialTree starDim // validCandidate (Forest.mk t T) q} ↦
      Forest.reconnectedScore (Forest.mk t T) Φ
        ((candidateEquiv (Forest.mk t T)).symm ⟨q, T.property⟩)) := by
  let V := {T : SpatialTree starDim | validCandidate (Forest.mk t T) q}
  let G (T : V) := Forest.mk t T
  let mark (T : V) := (candidateEquiv (G T)).symm ⟨q, T.property⟩
  let law (T : V) (b : Bond) := rawBondLaw q b (sideCode (G T) b true, sideCode (G T) b false)
  let (T : V) (b : Bond) : IsProbabilityMeasure (law T b) := by
    change IsProbabilityMeasure
      (rawBondLaw (rawCandidate (G T) (mark T)) b (sideCode (G T) b true, sideCode (G T) b false))
    rw [rawBondLaw_eq]
    let : IsProbabilityMeasure (Shearer.conditionedLaw (Relabel.markedTruth (mark T) b)) :=
      Shearer.conditionedLaw_probability _ (Relabel.markedTruth_matching (mark T) b)
    infer_instance
  let κ : Kernel V RawDraw := ⟨fun T ↦ Measure.infinitePi (law T), measurable_infinitePi law (by
    intro b
    exact (measurable_of_countable (rawBondLaw q b)).comp
      (((measurable_sideCode t b true).prodMk (measurable_sideCode t b false)).comp
        measurable_subtype_coe))⟩
  let : IsMarkovKernel κ := ⟨fun T ↦ inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (law T)))⟩
  let F (z : SpatialTree starDim × (ForestNames × RawDraw)) := Φ (decodeTest (rawTestCode (Forest.mk t z.1) q z.2))
  have hF : Measurable F := hΦ.comp (measurable_rawTestCode t q)
  have hr : Measurable (fun z : (V × RawDraw) × ForestNames ↦ (z.1.1.val, (z.2, z.1.2))) :=
    (measurable_subtype_coe.comp measurable_fst.fst).prodMk (measurable_snd.prodMk measurable_fst.snd)
  have hFn : Measurable (fun z : V × RawDraw ↦ ∫⁻ f, F (z.1.val, (f, z.2)) ∂nameLaw (Vertex ⊕ Incidence)) :=
    (hF.comp hr).lintegral_prod_right'
  have he (T : V) :
      (∫⁻ M, ∫⁻ f, F (T.val, (f, M)) ∂nameLaw (Vertex ⊕ Incidence) ∂κ T) =
        Forest.reconnectedScore (G T) Φ (mark T) := by
    have hF' : Measurable (fun z : ForestNames × RawDraw ↦ F (T.val, z)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    let μ := Shearer.independentCompletions (Relabel.markedTruth (mark T))
    let : IsProbabilityMeasure μ :=
      Shearer.independentCompletions_probability _ (Relabel.markedTruth_matching (mark T))
    have hμ : μ.map (encodeDraw (G T)) = κ T := rawCompletion_eq (G T) (mark T)
    have hmap : ((nameLaw (Vertex ⊕ Incidence)).prod μ).map (Prod.map id (encodeDraw (G T))) =
        (nameLaw (Vertex ⊕ Incidence)).prod (κ T) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_encodeDraw (G T)), Measure.map_id, hμ]
    rw [← lintegral_prod_symm' _ hF', ← hmap,
      lintegral_map hF' (measurable_id.prodMap (measurable_encodeDraw (G T)))]
    exact lintegral_congr fun z ↦ congrArg Φ (decode_rawTestCode (G T) (mark T) z.1 z.2)
  change Measurable (fun T : V ↦ Forest.reconnectedScore (G T) Φ (mark T))
  simpa only [he] using hFn.lintegral_kernel_prod_right' (κ := κ)

private def rawMarks (q : RawCandidate) (w : List ℕ) (a : Address) : Prop :=
  (q.2.1.2 = .inl w ∧ q.2.2.2 = .inr a) ∨ (q.2.2.2 = .inl w ∧ q.2.1.2 = .inr a)

private def indexedLeafScore (G : Forest) (Φ : TestInput → ℝ≥0∞)
    (w : List ℕ) (a : Address) (q : RawCandidate) : ℝ≥0∞ :=
  if h : validCandidate G q then
    if rawMarks q w a then Forest.reconnectedScore G Φ ((candidateEquiv G).symm ⟨q, h⟩) else 0
  else 0

private theorem leafScore_eq_indexed (G : Forest) (Φ : TestInput → ℝ≥0∞) (w : List ℕ) (a : Address) :
    G.leafScore Φ w a = ∑' q : RawCandidate, indexedLeafScore G Φ w a q := by
  unfold leafScore
  rw [← (candidateEquiv G).symm.tsum_eq]
  let S : Set RawCandidate := {q | validCandidate G q}
  calc
    _ = ∑' q : S, indexedLeafScore G Φ w a q.val := by
      apply tsum_congr
      intro q
      rw [indexedLeafScore, dite_eq_left q.property]
      rfl
    _ = _ := by
      rw [tsum_subtype S]
      apply tsum_congr
      intro q
      by_cases h : q ∈ S
      · exact Set.indicator_of_mem h _
      · rw [Set.indicator_of_notMem h, indexedLeafScore, dite_eq_right (show ¬validCandidate G q from h)]

/-- The score at two fixed addresses is measurable in the far tree, using
the bond completion laws on a common space of ambient incidences. -/
theorem measurable_leafScore (t : OrdinarySample) (w : List ℕ) (a : Address)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (fun T : SpatialTree starDim ↦ (Forest.mk t T).leafScore Φ w a) := by
  simp only [leafScore_eq_indexed]
  apply Measurable.tsum
  intro q
  have hm : Measurable (fun T : {T : SpatialTree starDim // validCandidate (Forest.mk t T) q} ↦
      if rawMarks q w a then Forest.reconnectedScore (Forest.mk t T) Φ
        ((candidateEquiv (Forest.mk t T)).symm ⟨q, T.property⟩) else 0) := by
    by_cases h : rawMarks q w a
    · simp only [ite_eq_left h]
      exact measurable_candidateScore t q hΦ
    · simp only [ite_eq_right h]
      exact measurable_const
  exact hm.dite measurable_const (measurableSet_validCandidate t q)

end Measurability

private theorem leafScore_zero_of_absent (G : Forest) (Φ : TestInput → ℝ≥0∞)
    (w : List ℕ) {a : Address} (ha : a ∉ G.eternal.vertices) :
    G.leafScore Φ w a = 0 := by
  have h (p : G.FacingPair) : ¬G.marksLeaves p w a := by
    intro hp
    obtain ⟨_, hl, _⟩ := Forest.markedLeaves_incidences G p w a hp
    exact ha hl.1
  simp only [leafScore, h, ite_false, tsum_zero]

private theorem measurable_leafScore_sum (t : OrdinarySample) (w : List ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (fun T : SpatialTree starDim ↦ ∑' v : T.vertices, (Forest.mk t T).leafScore Φ w v.val) := by
  have he (T : SpatialTree starDim) :
      (∑' v : T.vertices, (Forest.mk t T).leafScore Φ w v.val) =
        ∑' a : Address, (Forest.mk t T).leafScore Φ w a := by
    rw [tsum_subtype T.vertices]
    apply tsum_congr
    intro a
    by_cases ha : a ∈ T.vertices
    · exact Set.indicator_of_mem ha _
    · rw [Set.indicator_of_notMem ha, leafScore_zero_of_absent _ _ _ ha]
  simp only [he]
  exact Measurable.tsum fun a ↦ measurable_leafScore t w a hΦ

theorem leafScore_sameRooted (t : OrdinarySample) (w : List ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) {T T' : PointedTree starDim} (h : SameRootedTree T T') :
    (Forest.mk t T.tree).leafScore Φ w T.root.val = (Forest.mk t T'.tree).leafScore Φ w T'.root.val := by
  obtain ⟨e, hr, hs, ha⟩ := h
  let r : Relabel (Forest.mk t T.tree) (Forest.mk t T'.tree) :=
    ⟨rfl, fun _ _ ↦ rfl, e, hs, ha⟩
  have hv : r.address T.root.val = T'.root.val :=
    (r.address_of_mem T.root.property).trans (congrArg Subtype.val hr)
  exact (r.leafScore_eq Φ hΦ w T.root.property).symm.trans
    (congrArg ((Forest.mk t T'.tree).leafScore Φ w) hv)

/-- The marked score depends only on the far component's spatial
isomorphism class with its root fixed. -/
def leafClassScore (t : OrdinarySample) (w : List ℕ) (Φ : TestInput → ℝ≥0∞)
    (hΦ : measurableTest Φ) : RootedTreeClass starDim → ℝ≥0∞ :=
  Quot.lift (fun T : PointedTree starDim ↦ (Forest.mk t T.tree).leafScore Φ w T.root.val)
    (fun _ _ h ↦ leafScore_sameRooted t w hΦ h)

@[simp] theorem leafClassScore_rootAt (t : OrdinarySample) (w : List ℕ)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) (T : SpatialTree starDim) (v : T.vertices) :
    leafClassScore t w Φ hΦ (rootAt T v) = (Forest.mk t T).leafScore Φ w v.val := rfl

section PointedMeasurability

local instance finalAddressSpace : MeasurableSpace Address := ⊤
local instance finalAddressDiscrete : DiscreteMeasurableSpace Address := ⟨fun _ ↦ trivial⟩

theorem measurable_leafClassScore (t : OrdinarySample) (w : List ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (leafClassScore t w Φ hΦ) := by
  change Measurable (fun T : PointedTree starDim ↦ (Forest.mk t T.tree).leafScore Φ w T.root.val)
  have ht : Measurable (fun T : PointedTree starDim ↦ T.tree) := measurable_comap_iff.mpr
    (measurable_pointedCode.fst.prodMk
      (measurable_pointedCode.snd.fst.prodMk measurable_pointedCode.snd.snd.fst))
  have hr : Measurable (fun T : PointedTree starDim ↦ T.root.val) := measurable_pointedCode.snd.snd.snd
  have he (T : PointedTree starDim) :
      (Forest.mk t T.tree).leafScore Φ w T.root.val =
        ∑' a : Address, if T.root.val = a then (Forest.mk t T.tree).leafScore Φ w a else 0 := by
    rw [tsum_eq_single T.root.val (fun a ha ↦ ite_eq_right (Ne.symm ha)), ite_eq_left rfl]
  simp only [he]
  exact Measurable.tsum fun a ↦ ((measurable_leafScore t w a hΦ).comp ht).ite
    (measurableSet_eq_fun hr measurable_const) measurable_const

end PointedMeasurability

private theorem marks_leafFacing {G : Forest} (p : G.FacingPair) (w : List ℕ)
    (v : G.eternal.vertices) (hp : G.marksLeaves p w v.val) :
    rootAt G.eternal v ∈ leafFacing (G.site (.inl w.dropLast)) (G.site (.inl w)) := by
  have face {i j : Incidence} (hf : G.FacingLeaves i j)
      (hm : (i.2 = .inl w ∧ j.2 = .inr v.val) ∨ (j.2 = .inl w ∧ i.2 = .inr v.val)) :
      rootAt G.eternal v ∈ leafFacing (G.site (.inl w.dropLast)) (G.site (.inl w)) := by
    obtain ⟨w', a, b, rfl, rfl, _, hl, _, hx, hy⟩ := hf
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at hm
    obtain ⟨rfl, he⟩ := hm
    change atLeafFacing _ _ ⟨G.eternal, v⟩
    exact ⟨he ▸ hx.symm, b, he ▸ hl, hy.symm⟩
  rcases p.property with h | h
  · exact face h hp
  · exact face h hp.symm

private theorem leafFacing_indicator_leafClassScore (t : OrdinarySample) (w : List ℕ)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (T : SpatialTree starDim) (v : T.vertices) :
    (leafFacing (position 0 t.2 w.dropLast) (position 0 t.2 w)).indicator
      (leafClassScore t w Φ hΦ) (rootAt T v) = (Forest.mk t T).leafScore Φ w v.val := by
  by_cases h : rootAt T v ∈ leafFacing (position 0 t.2 w.dropLast) (position 0 t.2 w)
  · rw [Set.indicator_of_mem h, leafClassScore_rootAt]
  · have hz (p : (Forest.mk t T).FacingPair) : ¬(Forest.mk t T).marksLeaves p w v.val :=
      fun hp ↦ h (marks_leafFacing p w v hp)
    simp only [Set.indicator_of_notMem h, leafScore, hz, ite_false, tsum_zero]

end Forest

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

/-- Descent holds on the entire pointed quotient, hence also on the
facing-leaf class used in the Palm formula. -/
theorem leafScore_descends (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    ∃ F : RootedTreeClass starDim → ℝ≥0∞, Measurable F ∧
      ∀ (T : SpatialTree starDim) (v : T.vertices),
        F (rootAt T v) = (Forest.mk c.ordinary T).leafScore Φ c.1.exitWord v.val :=
  ⟨Forest.leafClassScore c.ordinary c.1.exitWord Φ hΦ,
    Forest.measurable_leafClassScore _ _ hΦ, fun _ _ ↦ rfl⟩

private theorem ordinaryEvent_position {t : OrdinarySample} (h : t ∈ c.ordinaryEvent)
    (w : List ℕ) (hw : w ∈ ordinaryTree c.1.degree) :
    position 0 t.2 w = position 0 c.ordinary.2 w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    have hv : v ++ [j] ∈ c.1.steps :=
      SpatialCutPrefix.proper_prefix_mem_steps c (by simp) (List.prefix_refl _) hw
    rw [position_child, position_child, ih (Descriptive.Tree.mem_of_append hw)]
    exact congrArg (fun d ↦ _ + dirVec d) (h.2 _ hv)

/-- The ordinary event fixes all the vertices and spatial positions that
the marked forest experiment reads. -/
theorem ordinaryEvent_leafScore {t : OrdinarySample} (h : t ∈ c.ordinaryEvent)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (T : SpatialTree starDim) (a : Address) :
    (Forest.mk t T).leafScore Φ c.1.exitWord a =
      (Forest.mk c.ordinary T).leafScore Φ c.1.exitWord a := by
  by_cases ha : a ∈ T.vertices
  · let e : Forest.Relabel (Forest.mk c.ordinary T) (Forest.mk t T) :=
      ⟨(c.ordinaryEvent_tree h).symm, c.ordinaryEvent_position h, Equiv.refl _,
        fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
    have he : e.address a = a := e.address_of_mem ha
    simpa only [he] using e.leafScore_eq Φ hΦ c.1.exitWord ha
  · rw [Forest.leafScore_zero_of_absent _ _ _ ha, Forest.leafScore_zero_of_absent _ _ _ ha]

end SpatialCutPrefix

private def prefixScoreSum (Φ : TestInput → ℝ≥0∞) (c : SpatialCutPrefix) (T : SpatialTree starDim) : ℝ≥0∞ :=
  ∑' v : T.vertices, (Forest.mk c.ordinary T).leafScore Φ c.1.exitWord v.val

private theorem forestValue_eq_ordinaryPrefixes (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    (t : OrdinarySample) (hf : (ordinaryTree t.1 : Set (List ℕ)).Finite) (T : SpatialTree starDim) :
    forestValue Φ t T = ∑' c : SpatialCutPrefix,
      c.ordinaryEvent.indicator (fun _ ↦ prefixScoreSum Φ c T) t := by
  let C : Set SpatialCutPrefix := {c | t ∈ c.ordinaryEvent}
  let L : Set (List ℕ) := {w | OrdinaryLeaf t w}
  let f (c : C) : L := ⟨c.val.1.exitWord, c.val.ordinaryEvent_leaf c.property⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro c d he
      have hw : c.val.1.exitWord = d.val.1.exitWord := congrArg Subtype.val he
      obtain ⟨_, _, hu⟩ := SpatialCutPrefix.existsUnique_ordinary t (f c).property hf
      exact Subtype.ext ((hu c.val ⟨rfl, c.property⟩).trans (hu d.val ⟨hw.symm, d.property⟩).symm)
    · intro w
      obtain ⟨c, ⟨ha, hc⟩, _⟩ := SpatialCutPrefix.existsUnique_ordinary t w.property hf
      exact ⟨⟨c, hc⟩, Subtype.ext ha⟩
  rw [(Forest.mk t T).forestValue_eq_leafScores Φ hΦ]
  calc
    _ = ∑' c : C, ∑' v : T.vertices, (Forest.mk t T).leafScore Φ c.val.1.exitWord v.val :=
      ((Equiv.ofBijective f hbij).tsum_eq (fun w : L ↦
        ∑' v : T.vertices, (Forest.mk t T).leafScore Φ w.val v.val)).symm
    _ = ∑' c : C, prefixScoreSum Φ c.val T := by
      apply tsum_congr
      intro c
      exact tsum_congr fun v ↦ c.val.ordinaryEvent_leafScore c.property hΦ T v.val
    _ = _ := tsum_subtype C (fun c ↦ prefixScoreSum Φ c T)

private theorem lintegral_forestValue_eq_ordinaryPrefixes {U : Type*} [MeasurableSpace U]
    (ν : Measure U) (view : U → SpatialTree starDim) (hv : Measurable view)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) (t : OrdinarySample)
    (hf : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    (∫⁻ u, forestValue Φ t (view u) ∂ν) = ∑' c : SpatialCutPrefix,
      c.ordinaryEvent.indicator (fun _ ↦ ∫⁻ u, prefixScoreSum Φ c (view u) ∂ν) t := by
  let f (c : SpatialCutPrefix) (u : U) :=
    c.ordinaryEvent.indicator (fun _ ↦ prefixScoreSum Φ c (view u)) t
  have hm (c : SpatialCutPrefix) : Measurable (f c) := by
    by_cases hc : t ∈ c.ordinaryEvent
    · simp only [f, Set.indicator_of_mem hc]
      exact (Forest.measurable_leafScore_sum c.ordinary c.1.exitWord hΦ).comp hv
    · simp only [f, Set.indicator_of_notMem hc]
      exact measurable_const
  calc
    _ = ∫⁻ u, ∑' c, f c u ∂ν :=
      lintegral_congr fun u ↦ forestValue_eq_ordinaryPrefixes Φ hΦ t hf (view u)
    _ = ∑' c, ∫⁻ u, f c u ∂ν := lintegral_tsum fun c ↦ (hm c).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro c
      by_cases hc : t ∈ c.ordinaryEvent
      · simp only [f, Set.indicator_of_mem hc]
      · simp only [f, Set.indicator_of_notMem hc, lintegral_zero]

/-- Proposition 3.6 under the stated Palm normalization (lines 664–683). -/
theorem cuttingIdentity_proved {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree starDim) :
    CuttingIdentityStatement p ν view := by
  intro hv hPalm Φ hΦ
  let F (c : SpatialCutPrefix) := Forest.leafClassScore c.ordinary c.1.exitWord Φ hΦ
  have hF (c : SpatialCutPrefix) : Measurable (F c) :=
    Forest.measurable_leafClassScore _ _ hΦ
  have hleft : ∀ᵐ ω ∂spatialLaw p starDim,
      kestenValue Φ ω = ∑' c : SpatialCutPrefix,
        c.kestenEvent.indicator (fun z ↦ F c (rootAt (c.cutForest z).eternal
          (farLeaf c.departureSite c.arrivalSite (c.continuation z)))) ω := by
    filter_upwards [kestenValue_eq_prefixLeafScores_ae p Φ hΦ] with ω hω
    refine hω.trans (tsum_congr fun c ↦ ?_)
    rfl
  have hfaces (c : SpatialCutPrefix) (T : SpatialTree starDim) (v : T.vertices) :
      (leafFacing c.departureSite c.arrivalSite).indicator (F c) (rootAt T v) =
        (Forest.mk c.ordinary T).leafScore Φ c.1.exitWord v.val :=
    Forest.leafFacing_indicator_leafClassScore c.ordinary c.1.exitWord hΦ T v
  have hfin : ∀ᵐ t ∂ordinarySpatialLaw p, (ordinaryTree t.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  rw [lintegral_congr_ae hleft]
  refine (prefix_leafPalm_integral p ν view hPalm F hF).trans ?_
  congr 1
  simp_rw [hfaces]
  apply lintegral_congr_ae
  filter_upwards [hfin] with t ht
  exact (lintegral_forestValue_eq_ordinaryPrefixes ν view hv Φ hΦ t ht).symm

/-! ### Cutting at the ordinary radius (revised Proposition 3.8) -/

/-- The score F_T at the distinguished vertex. Each ordinary nonroot leaf
contributes its reconnected score, already integrated over names and draws. -/
def markedScore (t : OrdinarySample) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    (q : RootedTreeClass starDim) : ℝ≥0∞ :=
  ∑' w : {w : List ℕ // OrdinaryLeaf t w}, Forest.leafClassScore t w.val Φ hΦ q

theorem measurable_markedScore (t : OrdinarySample) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) : Measurable (markedScore t Φ hΦ) :=
  Measurable.tsum fun w ↦ Forest.measurable_leafClassScore t w.val hΦ

namespace SpatialCutPrefix

variable (c : SpatialCutPrefix)

/-- The entire ordinary tree, including the new leaf, fixes the box on
this event. Directions outside the realized tree have no effect. -/
theorem ordinaryEvent_radiusNat {t : OrdinarySample} (h : t ∈ c.ordinaryEvent) :
    Ord.radiusNat t = Ord.radiusNat c.ordinary := by
  have he : Ord.radius t = Ord.radius c.ordinary := by
    unfold Ord.radius
    refine iSup_congr fun w ↦ ?_
    have hw : w ∈ ordinaryTree t.1 ↔ w ∈ ordinaryTree c.ordinary.1 :=
      Set.ext_iff.mp (c.ordinaryEvent_tree h) w
    by_cases hv : w ∈ ordinaryTree c.ordinary.1
    · rw [ite_eq_left (hw.mpr hv), ite_eq_left hv, c.ordinaryEvent_position h w hv]
    · rw [ite_eq_right (mt hw.mp hv), ite_eq_right hv]
  simp only [Ord.radiusNat, he]

/-- The start of the eternal tree must be the site of the ordinary
parent, hence is in the very box used for the visit average. -/
theorem departureSite_mem_cube :
    c.departureSite ∈ latticeCube 0 (Ord.radiusNat c.ordinary) := by
  have ht : (ordinaryTree c.ordinary.1 : Set (List ℕ)).Finite := by
    rw [c.ordinaryEvent_tree c.ordinary_mem_event, c.tree_vertices]
    exact c.1.parents.finite_toSet.union (Set.finite_singleton _)
  have hp : c.1.exitWord.dropLast ∈ ordinaryTree c.ordinary.1 :=
    Descriptive.Tree.mem_of_append
      ((List.dropLast_append_getLast c.1.exit_nonempty).symm ▸ c.1.legal)
  rw [mem_latticeCube_iff_dist_le _ _ (by positivity), dist_comm]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_natCast, Ord.radiusNat_spec_of_finite _ ht, Ord.radius]
  apply le_iSup_of_le c.1.exitWord.dropLast
  rw [ite_eq_left hp]
  exact le_rfl

/-- A single prefix with the facing condition exposed for the entrance integral. -/
def facingScore (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) : RootedTreeClass starDim → ℝ≥0∞ :=
  (leafFacing c.departureSite c.arrivalSite).indicator
    (Forest.leafClassScore c.ordinary c.1.exitWord Φ hΦ)

theorem measurable_facingScore {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (c.facingScore Φ hΦ) :=
  (Forest.measurable_leafClassScore _ _ hΦ).indicator (measurableSet_leafFacing _ _)

theorem ordinaryEvent_facingScore {t : OrdinarySample} (h : t ∈ c.ordinaryEvent)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) (q : RootedTreeClass starDim) :
    Forest.leafClassScore t c.1.exitWord Φ hΦ q = c.facingScore Φ hΦ q := by
  refine Quot.inductionOn q fun ⟨T, v⟩ ↦ ?_
  exact (c.ordinaryEvent_leafScore h hΦ T v.val).trans
    (Forest.leafFacing_indicator_leafClassScore c.ordinary c.1.exitWord hΦ T v).symm

end SpatialCutPrefix

/-- A countable, jointly measurable version of the marked score. The event
in each term fixes both the ordinary positions and the distinguished leaf. -/
def markedScoreByPrefix (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    (t : OrdinarySample) (q : RootedTreeClass starDim) : ℝ≥0∞ :=
  ∑' c : SpatialCutPrefix, c.ordinaryEvent.indicator (fun _ ↦ c.facingScore Φ hΦ q) t

theorem measurable_markedScoreByPrefix {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    Measurable (Function.uncurry (markedScoreByPrefix Φ hΦ)) := by
  refine Measurable.tsum fun c ↦ ?_
  exact ((c.measurable_facingScore hΦ).comp measurable_snd).indicator
    (measurable_fst c.measurableSet_ordinaryEvent)

/-- A finite ordinary tree contributes one prefix per nonroot leaf.
For the one-vertex tree both index sets are empty. -/
theorem markedScore_eq_byPrefix (t : OrdinarySample)
    (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) (q : RootedTreeClass starDim) :
    markedScore t Φ hΦ q = markedScoreByPrefix Φ hΦ t q := by
  let C : Set SpatialCutPrefix := {c | t ∈ c.ordinaryEvent}
  let L : Set (List ℕ) := {w | OrdinaryLeaf t w}
  let leaf (c : C) : L := ⟨c.val.1.exitWord, c.val.ordinaryEvent_leaf c.property⟩
  have hbij : Function.Bijective leaf := by
    constructor
    · intro c d he
      have hw : c.val.1.exitWord = d.val.1.exitWord := congrArg Subtype.val he
      obtain ⟨_, _, hu⟩ := SpatialCutPrefix.existsUnique_ordinary t (leaf c).property ht
      exact Subtype.ext ((hu c.val ⟨rfl, c.property⟩).trans (hu d.val ⟨hw.symm, d.property⟩).symm)
    · intro w
      obtain ⟨c, ⟨hw, hc⟩, _⟩ := SpatialCutPrefix.existsUnique_ordinary t w.property ht
      exact ⟨⟨c, hc⟩, Subtype.ext hw⟩
  calc
    _ = ∑' c : C, Forest.leafClassScore t (leaf c).val Φ hΦ q :=
      ((Equiv.ofBijective leaf hbij).tsum_eq (fun w : L ↦
        Forest.leafClassScore t w.val Φ hΦ q)).symm
    _ = ∑' c : C, c.val.facingScore Φ hΦ q :=
      tsum_congr fun c ↦ c.val.ordinaryEvent_facingScore c.property hΦ q
    _ = _ := tsum_subtype C (fun c ↦ c.facingScore Φ hΦ q)

/-- The sum over starting sites commutes with the prefix expansion.
Only on the event of that prefix do we replace the random radius. -/
theorem marked_atStarts_eq_prefixes (p : CriticalOffspring) (t : OrdinarySample)
    (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    atStarts p (Ord.radiusNat t) (fun x ω ↦
      markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω))) =
      ∑' c : SpatialCutPrefix, c.ordinaryEvent.indicator (fun _ ↦
        atStarts p (Ord.radiusNat c.ordinary) (fun x ω ↦
          c.facingScore Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω)))) t := by
  let f (c : SpatialCutPrefix) (x : Site starDim) (ω : SpatialSample starDim) :=
    c.ordinaryEvent.indicator (fun _ ↦
      c.facingScore Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω))) t
  have hm (c : SpatialCutPrefix) (x : Site starDim) : Measurable (f c x) := by
    by_cases hc : t ∈ c.ordinaryEvent
    · simp only [f, Set.indicator_of_mem hc]
      exact (measurable_reroot_integrands x (Ord.radiusNat t) (c.measurable_facingScore hΦ)).1
    · simp only [f, Set.indicator_of_notMem hc]
      exact measurable_const
  calc
    _ = atStarts p (Ord.radiusNat t) (fun x ω ↦ ∑' c, f c x ω) := by
      apply congrArg (atStarts p (Ord.radiusNat t))
      exact funext fun x ↦ funext fun ω ↦ markedScore_eq_byPrefix t ht hΦ _
    _ = ∑' c, atStarts p (Ord.radiusNat t) (f c) := by
      unfold atStarts
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      exact Finset.sum_congr rfl fun x _ ↦ lintegral_tsum fun c ↦ (hm c x).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro c
      by_cases hc : t ∈ c.ordinaryEvent
      · simp only [f, Set.indicator_of_mem hc, c.ordinaryEvent_radiusNat hc]
      · simp [f, Set.indicator_of_notMem hc, atStarts]

private theorem ordinarySpatial_finite_ae (p : CriticalOffspring) :
    ∀ᵐ t ∂ordinarySpatialLaw p, (ordinaryTree t.1 : Set (List ℕ)).Finite :=
  Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)

/-- Measurability for the outer integral, with the box still sampled from t. -/
theorem aemeasurable_marked_atStarts (p : CriticalOffspring) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    AEMeasurable (fun t ↦ atStarts p (Ord.radiusNat t) (fun x ω ↦
      markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω)))) (ordinarySpatialLaw p) := by
  let g (c : SpatialCutPrefix) := atStarts p (Ord.radiusNat c.ordinary) (fun x ω ↦
    c.facingScore Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω)))
  have hm : Measurable (fun t ↦ ∑' c : SpatialCutPrefix,
      c.ordinaryEvent.indicator (fun _ ↦ g c) t) :=
    Measurable.tsum fun c ↦ measurable_const.indicator c.measurableSet_ordinaryEvent
  refine hm.aemeasurable.congr ?_
  filter_upwards [ordinarySpatial_finite_ae p] with t ht
  exact (marked_atStarts_eq_prefixes p t ht hΦ).symm

/-- Cancel the ordinary leaf probability p₀ and the eternal entrance
probability p₀/(2d) exactly once. The score itself need not be finite. -/
theorem cutFactor_mul_leaf_probs (p : CriticalOffspring) :
    cutFactor p * (p.μ 0 * (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹)) = 1 := by
  rw [cutFactor, div_eq_mul_inv]
  calc
    _ = ((2 * (starDim : ℝ≥0∞)) * (2 * (starDim : ℝ≥0∞))⁻¹) * (((p.μ 0) ^ 2)⁻¹ * (p.μ 0) ^ 2) := by
      simp only [pow_two]
      ac_rfl
    _ = 1 := by
      rw [ENNReal.mul_inv_cancel starDegree_ne_zero starDegree_ne_top,
        ENNReal.inv_mul_cancel (pow_ne_zero _ (leaf_probability_pos p).ne')
          (ENNReal.pow_ne_top (p.μ.apply_ne_top 0)), one_mul]

/-- The marked form of Proposition 3.8. The cut turns the spine-depth sum
into the ordinary nonroot-leaf sum. The matching is restored inside each
leaf score, using the density c(e) 1{e ∈ M} on the two-tree completion. -/
theorem marked_cut (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞)
    (hΦ : measurableTest Φ) :
    (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) = cutFactor p *
      ∫⁻ t, atStarts p (Ord.radiusNat t) (fun x ω ↦
        markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω)))
        ∂ordinarySpatialLaw p := by
  have hpref := prefix_leafFacing_integral p
    (fun c ↦ latticeCube 0 (Ord.radiusNat c.ordinary)) SpatialCutPrefix.departureSite_mem_cube
    (fun c ↦ Forest.leafClassScore c.ordinary c.1.exitWord Φ hΦ)
    (fun _ ↦ Forest.measurable_leafClassScore _ _ hΦ)
  have hleaves :
      (∫⁻ t, atStarts p (Ord.radiusNat t) (fun x ω ↦
        markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω))) ∂ordinarySpatialLaw p) =
        (p.μ 0 * (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹)) * ∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim := by
    refine Eq.trans ?_ (hpref.trans ?_)
    · apply lintegral_congr_ae
      filter_upwards [ordinarySpatial_finite_ae p] with t ht
      exact marked_atStarts_eq_prefixes p t ht hΦ
    · apply congrArg ((p.μ 0 * (p.μ 0 * (2 * (starDim : ℝ≥0∞))⁻¹)) * ·)
      apply lintegral_congr_ae
      filter_upwards [kestenValue_eq_prefixLeafScores_ae p Φ hΦ] with ω hω
      exact hω.symm
  rw [hleaves, ← mul_assoc, cutFactor_mul_leaf_probs, one_mul]

/-- Forget the distinguished leaf with T held fixed. In the visit-sum
identity each crossing has a unique pair of leaves. Its eternal leaf sits at
the ordinary parent's site, so restricting to V_r loses no crossing. -/
theorem marked_atStarts_eq_visitForestValue (p : CriticalOffspring) (t : OrdinarySample)
    (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    atStarts p (Ord.radiusNat t) (fun x ω ↦
      markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω))) =
      visitForestValue p Φ t := by
  rw [reroot_visits p (Ord.radiusNat t) (by positivity) _ (measurable_markedScore t hΦ)]
  exact (visitForestValue_eq_atStarts_visitSum p Φ hΦ t ht (markedScore t Φ hΦ)
    (fun _ _ ↦ rfl)).symm

theorem aemeasurable_visitForestValue (p : CriticalOffspring) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) : AEMeasurable (visitForestValue p Φ) (ordinarySpatialLaw p) := by
  refine (aemeasurable_marked_atStarts p hΦ).congr ?_
  filter_upwards [ordinarySpatial_finite_ae p] with t ht
  exact marked_atStarts_eq_visitForestValue p t ht hΦ

/-- Proposition 3.8 for every nonnegative measurable test, with one
reciprocal per eternal sample and no unrooted intensity parameter. -/
theorem cuttingIdentity_visits (p : CriticalOffspring) : VisitCutIdentity p := by
  intro Φ hΦ
  rw [marked_cut p Φ hΦ]
  apply congrArg (cutFactor p * ·)
  apply lintegral_congr_ae
  filter_upwards [ordinarySpatial_finite_ae p] with t ht
  exact marked_atStarts_eq_visitForestValue p t ht hΦ

end BRW.Cut

#print axioms BRW.Cut.SpatialCutPrefix.leafScore_descends
#print axioms BRW.Cut.SpatialCutPrefix.ordinaryEvent_leafScore
#print axioms BRW.Cut.cuttingIdentity_proved
