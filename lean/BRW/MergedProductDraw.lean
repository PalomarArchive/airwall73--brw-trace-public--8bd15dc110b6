module

public import BRW.IndependentCompletions

@[expose] public section

/-! Couple two product experiments. On selected coordinates a prescribed
measure-preserving relabelling is used, and on other coordinates an
independent draw is used. Both full product marginals are exact. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace BRW.Merged.Draw

variable {ι : Type*} {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem pi_map (f : ∀ i, α i → β i) (h : ∀ i, MeasurePreserving (f i) (μ i) (ν i)) :
    MeasurePreserving (fun x i ↦ f i (x i)) (Measure.infinitePi μ) (Measure.infinitePi ν) := by
  refine ⟨.of_eval fun i ↦ (h i).measurable.comp (measurable_pi_apply _),?_⟩
  rw [Measure.infinitePi_map_pi μ (fun i ↦ (h i).measurable)]
  exact congrArg Measure.infinitePi (funext fun i ↦ (h i).map_eq)

abbrev Joint (α β : ι → Type*) := (i : ι) → α i × β i

def joint := Measure.infinitePi fun i ↦ (μ i).prod (ν i)

def near (x : Joint α β) := fun i ↦ (x i).1

theorem near_preserving : MeasurePreserving near (joint μ ν) (Measure.infinitePi μ) :=
  pi_map _ _ (fun _ ↦ Prod.fst) (fun _ ↦ measurePreserving_fst)

variable (P : ι → Prop) (f : (i : ι) → P i → α i → β i)

def choose (i : ι) (z : α i × β i) := if hi : P i then f i hi z.1 else z.2

def full (x : Joint α β) := fun i ↦ choose P f i (x i)

omit [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] in
theorem full_eq (x : Joint α β) (i : ι) (hi : P i) :
    full P f x i = f i hi (near x i) := dite_eq_left hi

theorem full_preserving (h : ∀ i hi, MeasurePreserving (f i hi) (μ i) (ν i)) :
    MeasurePreserving (full P f) (joint μ ν) (Measure.infinitePi ν) := by
  apply pi_map _ _ (choose P f)
  intro i
  by_cases hi : P i
  · rw [show choose P f i = f i hi ∘ Prod.fst from funext fun _ ↦ dite_eq_left hi]
    exact (h i hi).comp measurePreserving_fst
  · rw [show choose P f i = Prod.snd from funext fun _ ↦ dite_eq_right hi]
    exact measurePreserving_snd

end BRW.Merged.Draw
