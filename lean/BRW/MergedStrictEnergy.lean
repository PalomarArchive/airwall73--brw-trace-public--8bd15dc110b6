module

public import BRW.MergedTerminalTips
import all BRW.ProofOutsideEstimate
import all BRW.TransienceOfZhu

@[expose] public section

/-! Dec23 Proposition 5.4 with the middle expectation. Truncate the
potential at the conditional reciprocal sum for the exact strict cut event.
Both endpoint potentials of each exterior edge are below this height. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Star
open Cut Five Simplified

open BRW.Cut (ExteriorGeometry currentAt NamedStar farInverse)
open private candidatesAt_finite sum_energy_below potential_superlevels_finite exteriorGeometry_ae
  current_divergence_ae iInf_farInverse_eq_zero_ae from BRW.ProofOutsideEstimate
open private gradientRegularity_of_represents from BRW.TransienceOfZhu

private theorem energy_below_strict {K : CutIntensity} {D : Observations 5}
    (hD : ExteriorGeometry D) (hTips : BothTips D)
    (hGrad : current K D = potentialCurrent K D)
    (hDiv : ∀ v : NamedStar,
      (∑ e ∈ (candidatesAt_finite hD v.2).toFinset, currentAt D (current K D) v e) =
        if (D.root, 0) = v then 1 else 0)
    (hdecay : (⨅ n : ℕ, conditionalCutMean K (farInverse n) D) = 0) (s : ℝ) :
    maxOutsideEnergy D (current K D) s ≤ conditionalCutMean K (strictCutInverse s) D := by
  by_cases hf : conditionalCutMean K (strictCutInverse s) D = ⊤
  · rw [hf]
    exact le_top
  let g (v : NamedStar) := (crossingPotential K D v.1).toReal
  let t := (conditionalCutMean K (strictCutInverse s) D).toReal
  let E (e : Candidate D) := potentialCurrent K D e ^ 2 / conductance D e
  have hn (e : Candidate D) : 0 ≤ E e := by unfold E conductance; positivity
  rw [hGrad,← show ENNReal.ofReal t = conditionalCutMean K (strictCutInverse s) D from
    ENNReal.ofReal_toReal hf]
  change (∑' e : Candidate D, if s < maxRadius (Five.project e) then ENNReal.ofReal (E e)
    else 0) ≤ ENNReal.ofReal t
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hn e)]
  apply ENNReal.ofReal_le_ofReal
  rw [hGrad] at hDiv
  apply sum_energy_below hD (potentialCurrent K D) g (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ rfl) (fun _ ↦ potential_superlevels_finite hD hdecay) hDiv ENNReal.toReal_nonneg
  intro e he
  have hx := potential_endpoints K hTips e (mem_filter.mp he).2
  exact ⟨ENNReal.toReal_mono hf hx.1, ENNReal.toReal_mono hf hx.2⟩

theorem strict_comparison {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : RepresentsCutIntensity p Q K) (hNorm : RootNormalized Q K)
    (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ D, maxOutsideEnergy D (current K D) s ∂Q) ≤
      ∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5 := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hc := cuttingIdentity_visits p
  have hr := ordinaryRadiusTail_reffree p
  have hv := reciprocal_visits_bound p
  have hg := current_eq_potentialCurrent_of_visits hc hDis
    (gradientRegularity_of_represents hDis hNorm) (finitePotentials_of_visit_bounds hc hDis hr hv)
  obtain ⟨C,_,hbound⟩ := lintegral_conditionalFarInverse_le_visits hc hDis hr hv
  have hDecay := iInf_farInverse_eq_zero_ae hDis hbound
  have he := hDis.setIntegral _ (measurable_strict hs) Set.univ MeasurableSet.univ
  have hu : onObservation Set.univ (strictCutInverse s) = strictCutInverse s := by
    funext v
    simp [onObservation]
  rw [Measure.restrict_univ,hu] at he
  refine le_trans ?_ he.le
  apply lintegral_mono_ae
  filter_upwards [exteriorGeometry_ae hDis hNorm, both_tips_ae hDis hNorm, hg,
    current_divergence_ae hDis hNorm,hDecay] with D hD ht hgrad hdiv hd
  exact energy_below_strict hD ht hgrad (hdiv hD) hd s

/-- Both inequalities for the same conditional current, with no radial
loss and with the very same intermediate integral. -/
theorem strict_energy (p : CriticalOffspring) :
    ∃ K : CutIntensity, RepresentsCutIntensity p (observationLaw p) K ∧
      RootNormalized (observationLaw p) K ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤
        (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ∧
      (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ≤
        ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨K,hDis,hNorm⟩ := exists_cutIntensity_reffree p
  obtain ⟨C,hC,h⟩ := (starCut_of_visits p).2
  exact ⟨K,hDis,hNorm,C,hC,fun s hs ↦ ⟨strict_comparison hDis hNorm s hs,h s hs⟩⟩

end BRW.Merged.Star
