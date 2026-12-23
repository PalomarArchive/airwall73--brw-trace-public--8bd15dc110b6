module

public import BRW.MergedConditional
public import Mathlib.Topology.Bases

@[expose] public section

/-! Countable tests for finite sets of continuous public names. -/

noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical ENNReal

namespace BRW.Merged

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T1Space X]

theorem subset_of_hits {A B : Set X} (hb : B.Finite)
    (h : ∀ u : countableBasis X, (∃ a ∈ A, a ∈ u.val) → ∃ b ∈ B, b ∈ u.val) : A ⊆ B := by
  intro a ha
  by_contra hn
  obtain ⟨u,hu,hau,hs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (show a ∈ Bᶜ from hn) hb.isClosed.isOpen_compl
  obtain ⟨b,hb',hbu⟩ := h ⟨u,hu⟩ ⟨a,ha,hau⟩
  exact hs hbu hb'

abbrev OpenCode (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y] :=
  Finset (countableBasis Y)

def hitRegion (L : OpenCode X) : Set X := ⋃ u ∈ L, u.val

omit [T1Space X] in
theorem open_hitRegion (L : OpenCode X) : IsOpen (hitRegion L) :=
  isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_of_mem_countableBasis u.property

/-- There is a countable choice of tests which can realize every subset
on a given finite list of actual names, including the empty subset. -/
theorem code_on_finite (A B : Set X) (ha : A.Finite) (hb : B.Finite) :
    ∃ L : OpenCode X, ∀ a ∈ A, a ∈ hitRegion L ↔ a ∈ B := by
  have sep (b : B) : ∃ u : countableBasis X, b.val ∈ u.val ∧ u.val ⊆ (A \ B)ᶜ := by
    obtain ⟨s,hs,hb',hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show b.val ∈ (A \ B)ᶜ from fun h ↦ h.2 b.property)
      (ha.sdiff.isClosed.isOpen_compl)
    exact ⟨⟨s,hs⟩,hb',hsub⟩
  choose u hu hs using sep
  let _ := hb.fintype
  refine ⟨Finset.univ.image u,fun a h ↦ ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨s,hs',has⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hs'
    exact Classical.byContradiction fun hn ↦ hs b has ⟨h,hn⟩
  · intro h'
    exact Set.mem_iUnion₂.mpr ⟨u ⟨a,h'⟩,Finset.mem_image.mpr
      ⟨⟨a,h'⟩,Finset.mem_univ _,rfl⟩,hu ⟨a,h'⟩⟩

variable {Ω O : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace O] {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : Ω → O}

theorem posterior_finite_set (ho : Measurable obs) (F : O → Set X)
    (hm : ∀ U : Set X, IsOpen U → MeasurableSet {o | ∃ x ∈ F o, x ∈ U})
    (hf : ∀ᵐ w ∂μ, (F (obs w)).Finite) :
    ∀ᵐ w ∂μ, ∀ᵐ y ∂condDistrib id obs μ (obs w), F (obs y) = F (obs w) := by
  have hits : ∀ᵐ w ∂μ, ∀ u : countableBasis X, ∀ᵐ y ∂condDistrib id obs μ (obs w),
      (∃ a ∈ F (obs w), a ∈ u.val) ↔ ∃ b ∈ F (obs y), b ∈ u.val :=
    ae_all_iff.mpr fun u ↦ posterior_test μ ho (hm u.val (isOpen_of_mem_countableBasis u.property))
  filter_upwards [hf,hits,posterior_ae ho hf] with w hw h hh
  filter_upwards [hh,ae_all_iff.mpr h] with y hy h'
  exact Set.Subset.antisymm (subset_of_hits hw fun u ↦ (h' u).mpr)
    (subset_of_hits hy fun u ↦ (h' u).mp)

end BRW.Merged
