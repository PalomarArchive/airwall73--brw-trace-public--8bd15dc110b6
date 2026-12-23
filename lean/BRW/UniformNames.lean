module

public import BranchingProcess.Field
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

/-! The auxiliary marks in §3.1. For a fixed tree use the disjoint sum of
its stars and its terminals as the coordinate type. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BRW

abbrev Name := unitInterval

def nameLaw (ι : Type*) : Measure (ι → Name) :=
  BranchingProcess.fieldMeasure volume

instance (ι : Type*) : IsProbabilityMeasure (nameLaw ι) :=
  inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure _))

theorem names_independent (ι : Type*) :
    iIndepFun (fun (i : ι) (f : ι → Name) ↦ f i) (nameLaw ι) :=
  BranchingProcess.coord_iIndepFun _

theorem name_uniform {ι : Type*} (i : ι) :
    (nameLaw ι).map (fun f ↦ f i) = volume :=
  BranchingProcess.map_coord _ i

/-- On a countable tree all marks are simultaneously distinct almost surely. -/
theorem names_injective_ae (ι : Type*) [Countable ι] :
    ∀ᵐ f ∂nameLaw ι, Function.Injective f := by
  have pair (i j : ι) (hij : i ≠ j) : ∀ᵐ f ∂nameLaw ι, f i ≠ f j := by
    have hmap := ((names_independent ι).indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [name_uniform, name_uniform] at hmap
    have hmeas : MeasurableSet {z : Name × Name | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    apply (ae_map_iff (μ := nameLaw ι) (p := fun z : Name × Name ↦ z.1 ≠ z.2)
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      hmeas).mp
    rw [hmap]
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    exact ae_of_all _ fun x ↦ ((volume : Measure Name).ae_ne x).mono fun _ h ↦ Ne.symm h
  have h : ∀ᵐ f ∂nameLaw ι, ∀ i j : ι, i ≠ j → f i ≠ f j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases he : i = j
    · simp [he]
    · exact (pair i j he).mono fun _ hf _ ↦ hf
  exact h.mono fun _ hf i j he ↦ Classical.byContradiction fun hn ↦ hf i j hn he

end BRW
