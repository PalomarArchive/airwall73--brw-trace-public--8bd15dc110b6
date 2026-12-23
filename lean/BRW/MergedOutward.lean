module

public import BRW.MergedFullExchange
public import BRW.MergedStarExchange
import all BRW.ProofOutsideEstimate

@[expose] public section

/-! Dec23 (4.4) and (4.5). The named pair has a fixed reference order.
Turn it outwards from the observed side before applying the test. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal Classical
namespace BRW.Merged.Star
open Cut Simplified
open private measurableSet_crosses from BRW.ProofOutsideEstimate
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideNameInhabited Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

variable [ambientStar : StarDimension]

def outward (t : TestInput) : TestInput :=
  if t.edge.1.carrier ∈ t.rootSide ∧ t.edge.2.carrier ∉ t.rootSide then t
  else {t with edge := t.edge.swap}

theorem outward_direction {t : TestInput} (h : t.edge ∈ crossing t.observations t.rootSide) :
    (outward t).observations = t.observations ∧ (outward t).rootSide = t.rootSide ∧
    (outward t).edge.1.carrier ∈ t.rootSide ∧ (outward t).edge.2.carrier ∉ t.rootSide ∧
    ((outward t).edge = t.edge ∨ (outward t).edge = t.edge.swap) := by
  rcases h.2 with he|he
  · rw [outward,ite_eq_left he]
    exact ⟨rfl,rfl,he.1,he.2,Or.inl rfl⟩
  · rw [outward,ite_eq_right (fun h ↦ he.2 h.1)]
    exact ⟨rfl,rfl,he.1,he.2,Or.inr rfl⟩

theorem measurable_outward {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    measurableTest (Φ ∘ outward) := by
  let side (z : TestCode) := z.2.2.2.2.1
  let edge (z : TestCode) := z.2.2.2.2.2
  have ha : Measurable side := by unfold side; fun_prop
  have he : Measurable edge := by unfold edge; fun_prop
  have hs : Measurable (fun z : TestCode ↦
      (z.1,z.2.1,z.2.2.1,z.2.2.2.1,side z,(edge z).swap) : TestCode → TestCode) :=
    measurable_fst.prodMk ((by fun_prop : Measurable (fun z : TestCode ↦ z.2.1)).prodMk
      ((by fun_prop : Measurable (fun z : TestCode ↦ z.2.2.1)).prodMk
        ((by fun_prop : Measurable (fun z : TestCode ↦ z.2.2.2.1)).prodMk
          (ha.prodMk (measurable_swap.comp he)))))
  change Measurable (fun z ↦ Φ (outward (decodeTest z)))
  unfold outward
  simp_rw [apply_ite Φ]
  exact Measurable.ite (measurableSet_crosses ha he true) hΦ (hΦ.comp hs)

theorem outward_pairlaw (p : CriticalOffspring) (z : Site starDim)
    {Φ : TestInput → ℝ≥0∞} (hΦ : measurableTest Φ) :
    vacantPathIntegral p z (Φ ∘ outward) = (2 * (starDim : ℝ≥0∞)) / (p.μ 0)^2 *
      ∫⁻ T, forestBoundaryMean z T (Φ ∘ outward) ∂(Ord.law p starDim).prod (Ord.law p starDim) :=
  vacant_path_forest_pairlaw p z _ (measurable_outward hΦ)

theorem outward_exchange (p : CriticalOffspring) {Φ : TestInput → ℝ≥0∞}
    (hΦ : measurableTest Φ) :
    (∫⁻ ω, kestenValue (Φ ∘ outward) ω ∂spatialLaw p starDim) =
      ∫⁻ ω, kestenValue (paperAverage (Φ ∘ outward)) ω ∂spatialLaw p starDim := by
  have hu (Ψ : TestInput → ℝ≥0∞) : onObservation Set.univ Ψ = Ψ := by
    funext u
    simp [onObservation]
  simpa only [hu] using endpoint_exchange_on p (measurable_outward hΦ) MeasurableSet.univ

end BRW.Merged.Star
