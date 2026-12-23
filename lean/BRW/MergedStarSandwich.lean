module

public import BRW.MergedStarMonotone

@[expose] public section

/-! Proposition 5.4 via Lemma 5.1 and the posterior spine of §5.1.
Work on one event for all real lower radii and test the energy on
arbitrary finite families of candidate edges before taking the supremum. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Star
open Cut Five Simplified

theorem segment_fatou (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ s : ℝ, 0 ≤ s →
      maxOutsideEnergy D (Five.current (intensity p) D) s ≤
        conditionalCutMean (intensity p) (strictCutInverse s) D := by
  filter_upwards [regular p,bounded_posterior p,mean_tendsto p] with D r hb hJ s hs
  change Regular p D at r
  have hm := r.supported hb
  refine ENNReal.summable.tsum_le_of_sum_le fun S ↦ ?_
  let T := S.filter fun e ↦ s < maxRadius (Five.project e)
  rw [← sum_filter,← ENNReal.ofReal_sum_of_nonneg fun e _ ↦
    div_nonneg (sq_nonneg _) (show 0 ≤ conductance D e from ((net r.geom).pos e).le)]
  have hlim := tendsto_finsetSum T fun e he ↦
    ((hJ e s (mem_filter.mp he).2).pow 2).div_const (conductance D e)
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim) ?_
  filter_upwards [eventually_gt_atTop s] with t ht
  exact ((net r.geom).local_le_energy (mean p D s t) T).trans (r.upper hm hs ht)

theorem to_spine (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞) (hm : measurableTest Φ) :
    (∫⁻ D, conditionalCutMean (intensity p) Φ D ∂observationLaw p) =
      ∫⁻ ω, kestenValue Φ ω ∂spatialLaw p 5 := by
  have he := (represents p).setIntegral _ hm Set.univ MeasurableSet.univ
  have hu : onObservation Set.univ Φ = Φ := by
    funext v
    simp [onObservation]
  rwa [Measure.restrict_univ,hu] at he

theorem segment_comparison (p : CriticalOffspring) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ D, maxOutsideEnergy D (Five.current (intensity p) D) s ∂observationLaw p) ≤
      ∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5 := by
  rw [← to_spine p _ (measurable_strict hs)]
  exact lintegral_mono_ae ((segment_fatou p).mono fun _ h ↦ h s hs)

/-- The constant is independent of the two real cutoffs. -/
theorem segment_energy (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (Five.current (intensity p) D) s ∂observationLaw p) ≤
        (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ∧
      (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ≤
        ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C,hC,h⟩ := (starCut_of_visits p).2
  exact ⟨C,hC,fun s hs ↦ ⟨segment_comparison p s hs,h s hs⟩⟩

end BRW.Merged.Star
