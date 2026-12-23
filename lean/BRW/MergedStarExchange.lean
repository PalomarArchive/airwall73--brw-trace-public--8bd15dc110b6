module

public import BRW.SimplifiedEndpointPairLaw
public import BRW.MergedStarPosterior

@[expose] public section

/-! Dec23 Propositions 4.2 and 4.3. The dimension in the site type,
the marked endpoint experiment and the prefactor is the same. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical
namespace BRW.Merged.Star
open Cut Simplified

section General
variable [ambientStar : StarDimension]

theorem boundary_average (z : Site starDim) (T : Ord.Sample starDim × Ord.Sample starDim)
    (Φ : TestInput → ℝ≥0∞) :
    forestBoundaryMean z T Φ = forestBoundaryMean z T (averageTest Φ) := by
  have h (D : Observations starDim) (A : Set Name) (Ψ : TestInput → ℝ≥0∞) :
      (∑' e : NamedEdge starDim, if e ∈ crossing D A then
        (D.conductance e : ℝ≥0∞) * Ψ ⟨D,A,e⟩ else 0) = crossingSum Ψ D A := by
    rw [crossingSum,tsum_subtype (crossing D A)
      (fun e ↦ (D.conductance e : ℝ≥0∞) * Ψ ⟨D,A,e⟩)]
    simp [Set.indicator_apply]
  unfold forestBoundaryMean
  dsimp only
  split
  · apply lintegral_congr
    intro X
    rw [h,h,crossingSum_average]
  · rfl

theorem finite_exchange (p : CriticalOffspring) (z : Site starDim)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    vacantPathIntegral p z Φ = vacantPathIntegral p z (averageTest Φ) := by
  rw [vacant_path_forest_pairlaw p z Φ hΦ,
    vacant_path_forest_pairlaw p z _ (measurableTest_average hΦ)]
  exact congrArg (_ * ·) (lintegral_congr fun T ↦ boundary_average z T Φ)

end General

theorem pairlaw (p : CriticalOffspring) (d : ℕ) (hd : 5 ≤ d) (z : Site d) :
    letI : StarDimension := ⟨d,hd⟩
    ∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
      vacantPathIntegral p z Φ = (2 * (d : ℝ≥0∞)) / (p.μ 0)^2 *
        ∫⁻ T, forestBoundaryMean z T Φ ∂(Ord.law p starDim).prod (Ord.law p starDim) := by
  letI : StarDimension := ⟨d,hd⟩
  exact vacant_path_forest_pairlaw p z

theorem exchange (p : CriticalOffspring) (d : ℕ) (hd : 5 ≤ d) :
    letI : StarDimension := ⟨d,hd⟩
    ∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
      (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
        ∫⁻ ω, kestenValue (paperAverage Φ) ω ∂spatialLaw p starDim := by
  letI : StarDimension := ⟨d,hd⟩
  exact fun _ h ↦ exchange_visits p h

theorem posterior_formula (p : CriticalOffspring) (d : ℕ) (hd : 5 ≤ d) :
    letI : StarDimension := ⟨d,hd⟩
    ∃ K : Intensity, RepresentsCutIntensity p (Five.observationLaw p) K ∧
      RootNormalized (Five.observationLaw p) K ∧
      ∀ᵐ D ∂Five.observationLaw p, ConditionalLaw K D := by
  letI : StarDimension := ⟨d,hd⟩
  exact exists_conditional_law p

end BRW.Merged.Star
