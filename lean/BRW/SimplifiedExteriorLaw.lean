module

public import BRW.SimplifiedSmallDisplacement
import all BRW.ProofOutsideEstimate
import all BRW.TransienceOfZhu

@[expose] public section

/-! Measurability of the strict maximum-endpoint energy of the signed
spine current in Corollary 4.3, using the observable enumeration of candidates. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Simplified
open Cut Five
open BRW.Cut (slotValue firstSlot)
open private measurable_slotValue measurableSet_firstSlot tsum_listed exteriorGeometry_ae
  measurable_toward measurable_terminalStar from BRW.ProofOutsideEstimate
open BRW (candidateSlots)
open private measurable_candidateSlots listed_candidateSlots measurable_observedConductance
  measurable_edgeTests from BRW.TransienceOfZhu
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideNameInhabited Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

local instance : MeasurableSpace (NamedTerminal 5) := @Cut.outsideTerminalMeasurable fiveStarDimension
local instance : Inhabited (NamedTerminal 5) := @Cut.outsideTerminalInhabited fiveStarDimension
local instance : MeasurableEq (NamedTerminal 5) := @Cut.outsideTerminalMeasurableEq fiveStarDimension

/-- The energy of the actual signed disintegrated current outside the strict
maximum-radius cutoff is measurable up to a null set. -/
theorem aemeasurable_maxOutsideEnergy (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) (s : ℝ) :
    AEMeasurable (fun D ↦ maxOutsideEnergy D (current K D) s) (observationLaw p) := by
  let e (n : ℕ) (D : Observations 5) := slotValue (candidateSlots D n)
  let A n := {D | firstSlot (candidateSlots D) n ∧ s < maxRadius (e n D).1.bond}
  let E (D : Observations 5) (v : NamedEdge 5) := ENNReal.ofReal ((spineCurrent K D v)^2 / (D.conductance v : ℝ))
  let f (D : Observations 5) := ∑' n, (A n).indicator (fun D ↦ E D (e n D)) D
  have hf : AEMeasurable f (observationLaw p) := by
    apply AEMeasurable.tsum; intro n
    have he : Measurable (e n) := measurable_slotValue.comp ((measurable_pi_apply n).comp measurable_candidateSlots)
    have hJ : AEMeasurable (fun D ↦ spineCurrent K D (e n D)) (observationLaw p) :=
      (hK.measurable_mean _ (measurable_edgeTests he true).1).ennreal_toReal.sub
        (hK.measurable_mean _ (measurable_edgeTests he false).1).ennreal_toReal
    have hsites := (measurable_snd.comp measurable_terminalStar).prodMk measurable_toward
    have hρ := (measurable_of_countable (fun xy : Site 5 × Site 5 ↦ maxRadius s(xy.1,xy.2))).comp
      (hsites.comp (measurable_fst.comp he))
    exact (((hJ.pow_const 2).div (measurable_observedConductance he).aemeasurable).ennreal_ofReal).indicator
      ((measurableSet_firstSlot measurable_candidateSlots n).inter (measurableSet_lt measurable_const hρ))
  apply hf.congr
  filter_upwards [exteriorGeometry_ae hK hn] with D hD
  have h := tsum_listed (candidateSlots D) (fun v ↦ s < maxRadius v.1.bond) (E D)
  rw [listed_candidateSlots hD] at h
  change f D = ∑' v : D.pairs, if s < maxRadius v.val.1.bond then E D v.val else 0
  simp only [f,A,e,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [← h,tsum_subtype,tsum_subtype D.pairs (fun v ↦ if s < maxRadius v.1.bond then E D v else 0)]
  apply tsum_congr; intro v
  by_cases hv : v ∈ D.pairs <;> by_cases hs : s < maxRadius v.1.bond <;> simp [hv,hs]

/-- Integrating the unshifted exterior candidate energy under the shift
experiment gives its original observable expectation. -/
theorem mean_maxOutsideEnergy_shift (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) (s : ℝ) :
    (∫⁻ t, maxOutsideEnergy (shiftObservation t) (current K (shiftObservation t)) s ∂shiftExperiment p) =
      ∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p := by
  have hm := aemeasurable_maxOutsideEnergy p hK hn s
  rw [← (shiftExperiment_observation p).map_eq] at hm ⊢
  exact lintegral_comp' hm measurable_shiftObservation.aemeasurable

end BRW.Simplified
