module

public import BRW.MergedBoxEvents
public import BRW.MergedWindowExchange
import all BRW.CrossingPotentialConditional

@[expose] public section

/-! Multiply a local test by an arbitrary observable cylinder. The
union of the two regions is still a finite window. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Cut Five BRW.Merged.Star
open private measurable_onObservation from BRW.CrossingPotentialConditional
variable [ambientStar : StarDimension]

def Reads (Q : Region) (Φ : TestInput → ℝ≥0∞) : Prop :=
  ∀ D E A e, Agree Q D E → Φ ⟨D,A,e⟩ = Φ ⟨E,A,e⟩

variable {Φ : TestInput → ℝ≥0∞} {Q : Region} {t : ℝ} {C : ℝ≥0∞}

theorem uncap (s : Set (Observations starDim)) :
    cap t (onObservation s Φ) = onObservation s (cap t Φ) := by
  funext u
  simp only [cap,onObservation]
  split_ifs <;> rfl

theorem commute_average (s : Set (Observations starDim)) :
    paperAverage (onObservation s Φ) = onObservation s (paperAverage Φ) := by
  funext u
  by_cases h : u.observations ∈ s
  · simp [paperAverage,crossingSum,onObservation,h]
  · simp [paperAverage,crossingSum,onObservation,h]

theorem exchange_cylinder (p : CriticalOffspring) (ht : 0 ≤ t)
    (hm : measurableTest Φ) (hb : ∀ u, Φ u ≤ C) (hc : C ≠ ⊤) (hr : Reads Q Φ)
    (s : Set (Observations starDim)) (hs : Cylinder s) :
    (∫⁻ D in s, conditionalCutMean (intensity p) (cap t Φ) D ∂observationLaw p) =
      ∫⁻ D in s, conditionalCutMean (intensity p) (paperAverage (cap t Φ)) D ∂observationLaw p := by
  obtain ⟨hm',R,hR⟩ := hs
  let B := latticeCube 0 t ∪ (Q ∪ R)
  have h : measurableTest (cap t Φ) := Measurable.ite (measurable_out t) measurable_const hm
  rw [(represents p).setIntegral _ h s hm',
    (represents p).setIntegral _ (measurableTest_paperAverage h) s hm',← commute_average,← uncap]
  refine local_exchange p ht (Q := B) Finset.subset_union_left hc
    (measurable_onObservation hm' hm) ?_ ?_
  · intro u
    unfold onObservation
    split
    · exact hb _
    · exact zero_le
  · intro D E A e hd
    have hq := hr D E A e (hd.restrict (Finset.Subset.trans Finset.subset_union_left
      Finset.subset_union_right))
    have he := hR D E (hd.restrict (Finset.Subset.trans Finset.subset_union_right
      Finset.subset_union_right))
    by_cases hv : D ∈ s
    · simp only [onObservation,hq,ite_eq_left hv,ite_eq_left (he.mp hv)]
    · simp only [onObservation,ite_eq_right hv,ite_eq_right (he.not.mp hv)]

end BRW.Merged.Ports
