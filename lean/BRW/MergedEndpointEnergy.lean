module

public import BRW.MergedWindowCharge
public import BRW.MergedStarSandwich

@[expose] public section

/-! Proposition 5.4 along the finite endpoint route of the paper.
First pass to the annular limit at fixed t, then remove t under the
conditional intensity. The same posterior yields both inequalities. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified

theorem remove_radius (p : CriticalOffspring) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) =
      ⨆ k : ℕ, ∫⁻ ω, kestenValue (charge s k) ω ∂spatialLaw p 5 := by
  let F (k : ℕ) := conditionalCutMean (intensity p) (charge s k)
  have hm (k : ℕ) : AEMeasurable (F k) (observationLaw p) :=
    (represents p).measurable_mean _ (measurable_charge hs (Nat.cast_nonneg _))
  have hmono (D : Observations 5) : Monotone (fun k : ℕ ↦ F k D) :=
    fun _ _ h ↦ lintegral_mono fun m ↦ charge_mono s ⟨D,m.rootSide,m.edge⟩ (Nat.cast_le.mpr h)
  have he : ∀ᵐ D ∂observationLaw p, conditionalCutMean (intensity p)
      (strictCutInverse s) D = ⨆ k, F k D := by
    filter_upwards [regular p,bounded_posterior p] with D r hb
    change Regular p D at r
    have hu := r.supported hb
    exact (r.exhaust hu s).trans (iSup_congr fun k ↦ r.middle_charge hu s (Nat.cast_nonneg k))
  rw [← to_spine p _ (measurable_strict hs),lintegral_congr_ae he,
    lintegral_iSup' hm (ae_of_all _ hmono)]
  exact iSup_congr fun k ↦ to_spine p _ (measurable_charge hs (Nat.cast_nonneg k))

theorem endpoint_energy (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (Five.current (intensity p) D) s ∂observationLaw p) ≤
        (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ∧
      (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ≤
        ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C,hC,h⟩ := finite_radius_cost p
  refine ⟨C,hC,fun s hs ↦ ⟨segment_comparison p s hs,?_⟩⟩
  rw [remove_radius p hs]
  exact iSup_le fun k ↦ h s k hs (Nat.cast_nonneg k)

end BRW.Merged.Star
