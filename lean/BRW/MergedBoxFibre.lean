module

public import BRW.MergedBoxEvents
public import BRW.MergedHits

@[expose] public section

/-! Conditioning on all finite boxes recovers every public name.
At fixed spatial coordinates, the fibres are finite a.s. This permits
the use of a countable basis even though the names are continuous. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut hiding Sample
open Five BRW.Merged.Star
variable [ambientStar : StarDimension]

set_option synthInstance.maxSize 1024
local instance : Nonempty Sample :=
  ⟨(((fun _ ↦ ⟨1,0⟩),fun _ ↦ 0),fun _ ↦ (0,true)),(fun _ ↦ 0),fun _ ↦ ∅⟩

def hidden (p : CriticalOffspring) := condDistrib id view (law p)

theorem fibre {α β : Type} [TopologicalSpace α] [T1Space α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (p : CriticalOffspring) (F : Observations starDim → Set α) (f : α → β)
    (hf : Measurable f)
    (hh : ∀ u : Set α, MeasurableSet u → MeasurableSet {D | (F D ∩ u).Nonempty})
    (hl : ∀ b, ∃ Q : Region, ∀ D E, Agree Q D E → ∀ x, f x = b → (x ∈ F D ↔ x ∈ F E))
    (hfin : ∀ᵐ D ∂observationLaw p, ∀ b, {x ∈ F D | f x = b}.Finite) :
    ∀ᵐ w ∂law p, ∀ᵐ y ∂hidden p (view w), F (publicData y) = F (publicData w) := by
  let P (b : β) (o : Frame) := {x ∈ F o.data | f x = b}
  have hm (b : β) (u : Set α) (hu : IsOpen u) :
      MeasurableSet {o | ∃ a ∈ P b o, a ∈ u} := by
    obtain ⟨Q,hQ⟩ := hl b
    apply frame_hit
    constructor
    · have he : Frame.mk ⁻¹' {o | ∃ a ∈ P b o, a ∈ u} =
          {D | (F D ∩ (f ⁻¹' {b} ∩ u)).Nonempty} := by
        ext D
        exact ⟨fun ⟨a,⟨h,h'⟩,ha⟩ ↦ ⟨a,h,h',ha⟩,fun ⟨a,h,h',ha⟩ ↦ ⟨a,⟨h,h'⟩,ha⟩⟩
      rw [he]
      exact hh _ ((hf (MeasurableSet.singleton _)).inter hu.measurableSet)
    · refine ⟨Q,fun D E h ↦ ?_⟩
      exact ⟨fun ⟨a,⟨ha,hb⟩,hu⟩ ↦ ⟨a,⟨(hQ D E h a hb).mp ha,hb⟩,hu⟩,
        fun ⟨a,⟨ha,hb⟩,hu⟩ ↦ ⟨a,⟨(hQ D E h a hb).mpr ha,hb⟩,hu⟩⟩
  have h : ∀ᵐ w ∂law p, ∀ b, ∀ᵐ y ∂hidden p (view w), P b (view y) = P b (view w) :=
    ae_all_iff.mpr fun b ↦ posterior_finite_set measurable_view (P b) (hm b)
      (((observed_law p).quasiMeasurePreserving.ae hfin).mono fun _ h ↦ h b)
  filter_upwards [h] with w hw
  filter_upwards [ae_all_iff.mpr hw] with y hy
  ext a
  have ha := Set.ext_iff.mp (hy (f a)) a
  exact ⟨fun h ↦ (ha.mp ⟨h,rfl⟩).1,fun h ↦ (ha.mpr ⟨h,rfl⟩).1⟩

end BRW.Merged.Ports
