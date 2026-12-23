module

public import BRW.MergedInducedNetwork
public import BRW.MergedCylinderLimit

@[expose] public section

/-! Dec23 §1.4. The tree in a box is recorded on the *ambient* edge set.
Edges missing from the box have value false. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace BRW.Merged.UST
variable {V E : Type*} (G : Network V E) (A : Finset V)

def record (T : Finset (G.internal A)) (e : E) : Bool :=
  decide (e ∈ T.map (G.forget A))

theorem contains (T R : Finset (G.internal A)) :
    record G A T ∈ pattern (R.map (G.forget A)) ∅ ↔ R ⊆ T := by
  rw [← map_subset_map (f := G.forget A)]
  simp [record,pattern,fixes,subset_iff]

variable [Countable E]

def fromPMF (p : PMF (Finset (G.internal A))) : ProbabilityMeasure (E → Bool) :=
  ProbabilityMeasure.map ⟨p.toMeasure,inferInstance⟩ (record G A)

def law (h : (G.induced A).Connected) : ProbabilityMeasure (E → Bool) :=
  fromPMF G A ((G.induced A).treePMF h)

theorem probability (h : (G.induced A).Connected) (R : Finset (G.internal A)) :
    prob (law G A h) (R.map (G.forget A)) ∅ = (G.induced A).inclusion R := by
  let S := pattern (R.map (G.forget A)) ∅
  have hs : MeasurableSet S := ((clopen _ _).inter (clopen _ _)).isOpen.measurableSet
  have hr : Measurable (record G A) := measurable_of_finite _
  change (Measure.map (record G A) ((G.induced A).treePMF h).toMeasure S).toReal = _
  rw [Measure.map_apply hr hs]
  change (((G.induced A).treePMF h).toMeasure).real (record G A ⁻¹' S) = _
  rw [← integral_indicator_one (hs.preimage hr),(G.induced A).tree_expectation,Network.inclusion]
  congr 1
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [Set.indicator,Set.mem_preimage,S,contains,Pi.one_apply,mul_ite,mul_one,mul_zero]
  split_ifs <;> rfl

omit [Countable E] in
theorem uniform (h : (G.induced A).Connected) (hu : ∀ e, G.c e = 1) :
    law G A h = fromPMF G A (PMF.uniformOfFinset (G.induced A).trees
      (Network.trees_nonempty h)) := by
  have he (e : G.internal A) : (G.induced A).c e = 1 := hu e
  unfold law
  rw [(G.induced A).treePMF_uniform h he]

variable {G A}

theorem monotone {B : Finset V} (hA : (G.induced A).Connected)
    (hB : (G.induced B).Connected) (hAB : A ⊆ B)
    (S : Finset E) (hs : S ⊆ G.internal A) :
    prob (law G B hB) S ∅ ≤ prob (law G A hA) S ∅ := by
  obtain ⟨R,rfl⟩ := G.lift_labels hs
  have h := (G.expand hAB).inclusion hA hB R
  rwa [← probability,← probability,G.map_forget] at h

end BRW.Merged.UST
