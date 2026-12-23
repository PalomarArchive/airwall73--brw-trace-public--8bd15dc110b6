module

public import BRW.MergedFlow
public import BRW.SimplifiedResistanceLaw
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-! Conditioning the random flow again, this time on the simple
trace alone. The projection is a measurable function of the binary
array of present lattice bonds. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Merged.OnTrace
open Simplified Five

abbrev Bonds := Site 5 → Fin 5 → Bool

def bonds (ω : SpatialSample 5) : Bonds := fun x i ↦
  if presentBond 0 ω x (x+unit i) then true else false

def seen (t : ShiftSample) := bonds t.1.1

abbrev info := MeasurableSpace.comap seen inferInstance

theorem measurable_bonds : Measurable bonds :=
  Measurable.of_eval fun x ↦ Measurable.of_eval fun i ↦
    Measurable.ite (measurableSet_presentBond x (x+unit i)) measurable_const measurable_const

theorem measurable_seen : Measurable seen :=
  measurable_bonds.comp (measurable_fst.comp measurable_fst)

theorem info_le : info ≤ (inferInstance : MeasurableSpace ShiftSample) := measurable_seen.comap_le

theorem missing (x : Site 5) (i : Fin 5) :
    MeasurableSet[info] {t : ShiftSample | ¬ presentBond 0 t.1.1 x (x+unit i)} := by
  refine ⟨{B : Bonds | B x i = false},measurableSet_eq_fun
    ((measurable_pi_apply i).comp (measurable_pi_apply x)) measurable_const,?_⟩
  ext t
  simp [seen,bonds]

variable (p : CriticalOffspring)

def coordinate (x : Site 5) (i : Fin 5) (t : ShiftSample) := conditionalSpineFlow p t x i

theorem integrable (x : Site 5) (i : Fin 5) :
    Integrable (coordinate p x i) (shiftExperiment p) := integrable_condExp

def projected (t : ShiftSample) : LatticeCurrent := fun x i ↦
  (shiftExperiment p)[coordinate p x i | info] t

theorem factorization : ∃ θ : Bonds → LatticeCurrent, Measurable θ ∧ projected p = θ ∘ seen := by
  have h : Measurable[info] (projected p) := by
    let : MeasurableSpace ShiftSample := info
    exact .of_eval fun x ↦ .of_eval fun i ↦ stronglyMeasurable_condExp.measurable
  exact h.exists_eq_measurable_comp

theorem supported_ae :
    ∀ᵐ t ∂shiftExperiment p, supported t.1.1 (projected p t) := by
  unfold supported
  refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun i ↦ ?_
  let A := {t : ShiftSample | ¬ presentBond 0 t.1.1 x (x+unit i)}
  have hz : A.indicator (coordinate p x i) =ᵐ[shiftExperiment p] (0 : ShiftSample → ℝ) := by
    filter_upwards [conditionalSpineFlow_zero_of_missing p] with t ht
    by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h]
      exact ht x i h
    simp [h]
  have hc := (condExp_indicator (integrable p x i) (missing x i)).symm.trans
    (condExp_congr_ae hz)
  rw [condExp_zero] at hc
  filter_upwards [hc] with t ht h
  rw [Set.indicator_of_mem (show t ∈ A from h)] at ht
  exact ht

end BRW.Merged.OnTrace
