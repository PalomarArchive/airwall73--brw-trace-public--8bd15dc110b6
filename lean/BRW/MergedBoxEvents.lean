module

public import BRW.MergedLocalCuts
public import BRW.MergedStarPathLaw

@[expose] public section

/-! The observations read in finite boxes form a π-system. Allow a
different finite region for each event. Terminal and pair records on a
bond are read when both endpoints are in the region. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut Five
variable [ambientStar : StarDimension]

theorem Agree.restrict {Q R : Region} {D E : Observations starDim}
    (h : Agree R D E) (hle : Q ⊆ R) : Agree Q D E :=
  ⟨h.root,fun v hv ↦ h.stars v (hle hv),
    fun b hb ↦ h.terminals b (fun x hx ↦ hle (hb x hx)),
    fun b hb ↦ h.pairs b (fun x hx ↦ hle (hb x hx))⟩

def Cylinder (s : Set (Observations starDim)) :=
  MeasurableSet s ∧ ∃ Q : Region, ∀ D E, Agree Q D E → (D ∈ s ↔ E ∈ s)

theorem universal : Cylinder (Set.univ : Set (Observations starDim)) :=
  ⟨MeasurableSet.univ,∅,fun _ _ _ ↦ Iff.rfl⟩

theorem Cylinder.inter {s t : Set (Observations starDim)} (hs : Cylinder s) (ht : Cylinder t) :
    Cylinder (s ∩ t) := by
  obtain ⟨hs,Q,h⟩ := hs
  obtain ⟨ht,R,k⟩ := ht
  exact ⟨hs.inter ht,Q ∪ R,fun D E he ↦ and_congr
    (h D E (he.restrict Finset.subset_union_left))
    (k D E (he.restrict Finset.subset_union_right))⟩

structure Frame where
  data : Observations starDim

def generators : Set (Set Frame) := {s | Cylinder (Frame.mk ⁻¹' s)}

instance : MeasurableSpace Frame := MeasurableSpace.generateFrom generators

theorem generators_pi : IsPiSystem generators :=
  fun _ hs _ ht _ ↦ Cylinder.inter hs ht

theorem measurable_frame : Measurable Frame.mk :=
  measurable_generateFrom (fun _ hs ↦ hs.1)

theorem frame_hit {s : Set Frame} (hs : Cylinder (Frame.mk ⁻¹' s)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

def view (x : BRW.Merged.Star.Sample) := Frame.mk (BRW.Merged.Star.publicData x)

theorem measurable_view : Measurable view :=
  measurable_frame.comp BRW.Merged.Star.measurable_publicData

theorem internal_two (x y : Site starDim) : Internal {x,y} s(x,y) := by
  intro z hz
  exact Finset.mem_insert.mpr ((Sym2.mem_iff.mp hz).imp_right Finset.mem_singleton.mpr)

theorem Agree.terminal {x y : Site starDim} {D E : Observations starDim}
    (h : Agree {x,y} D E) (u : NamedTerminal starDim) (hu : (u.site,u.toward) = (x,y)) :
    u ∈ D.terminals ↔ u ∈ E.terminals := by
  have he := h.terminals _ (internal_two x y)
  have hb : u.bond = s(x,y) := congrArg (fun q : Site starDim × Site starDim ↦ s(q.1,q.2)) hu
  exact ⟨fun hm ↦ (show u ∈ E.terminalsOn s(x,y) from he ▸
    (show u ∈ D.terminalsOn s(x,y) from ⟨hm,hb⟩)).1,
    fun hm ↦ (show u ∈ D.terminalsOn s(x,y) from he.symm ▸
      (show u ∈ E.terminalsOn s(x,y) from ⟨hm,hb⟩)).1⟩

theorem Agree.edge {x y : Site starDim} {D E : Observations starDim}
    (h : Agree {x,y} D E) (e : NamedEdge starDim) (he : (e.1.site,e.1.toward) = (x,y)) :
    e ∈ D.pairs ↔ e ∈ E.pairs := by
  have hp := h.pairs _ (internal_two x y)
  have hb : e.1.bond = s(x,y) := congrArg (fun q : Site starDim × Site starDim ↦ s(q.1,q.2)) he
  have hh : e ∈ D.edgesOn s(x,y) ↔ e ∈ E.edgesOn s(x,y) := Set.ext_iff.mp hp e
  exact ⟨fun hm ↦ (hh.mp ⟨hm,hb⟩).1,fun hm ↦ (hh.mpr ⟨hm,hb⟩).1⟩

end BRW.Merged.Ports
