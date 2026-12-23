module

public import BRW.MergedTraceContraction

@[expose] public section

/-! A trace-only version of Theorem 1.2 on the original spatial sample. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Merged.OnTrace
open Simplified Five

def valid (F : SpatialSample 5 → LatticeCurrent) (ω : SpatialSample 5) :=
  supported ω (F ω) ∧ ∀ x, latticeDivergence (F ω) x = if x = 0 then 1 else 0

theorem measurable_valid {F : SpatialSample 5 → LatticeCurrent} (hf : Measurable F) :
    MeasurableSet {ω | valid F ω} := by
  have h (x : Site 5) (i : Fin 5) : Measurable (fun ω ↦ F ω x i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp hf)
  have hs : MeasurableSet {ω | supported ω (F ω)} := by
    simp only [supported,Set.ofPred_forall]
    refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun i ↦ ?_
    simp only [imp_iff_not_or,not_not,Set.ofPred_or]
    exact (measurableSet_presentBond x (x+unit i)).union (measurableSet_eq_fun (h x i) measurable_const)
  rw [show {ω | valid F ω} = {ω | supported ω (F ω)} ∩
    {ω | ∀ x, latticeDivergence (F ω) x = if x = 0 then 1 else 0} from rfl]
  refine hs.inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x ↦ measurableSet_eq_fun
    (Finset.measurable_sum _ fun i _ ↦ (h x i).sub (h (x-unit i) i)) measurable_const

theorem valid_ae (p : CriticalOffspring) (θ : Bonds → LatticeCurrent) (hθ : Measurable θ)
    (he : projected p = θ ∘ seen) :
    ∀ᵐ ω ∂spatialLaw p 5, valid (θ ∘ bonds) ω := by
  have hp := shiftExperiment_tree p
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable (measurable_valid (hθ.comp measurable_bonds))]
  filter_upwards [supported_ae p,divergence_ae p] with t hs hu
  rw [he] at hs hu
  exact ⟨hs,hu⟩

theorem trace_only (p : CriticalOffspring) :
    ∃ θ : Bonds → LatticeCurrent, Measurable θ ∧
      (∀ᵐ ω ∂spatialLaw p 5, supported ω (θ (bonds ω)) ∧
        (traceNet ω).UnitFlow (traceRoot 0 ω) (restrictFlow ω (θ (bonds ω)))) ∧
      (∫⁻ ω, traceInfResistance ω ∂spatialLaw p 5) ≤
        (∫⁻ ω, (traceNet ω).energy (restrictFlow ω (θ (bonds ω))) ∂spatialLaw p 5) ∧
      (∫⁻ ω, (traceNet ω).energy (restrictFlow ω (θ (bonds ω))) ∂spatialLaw p 5) < ⊤ := by
  obtain ⟨θ,hθ,he⟩ := factorization p
  have hu := valid_ae p θ hθ he
  refine ⟨θ,hθ,hu.mono (fun ω h ↦ ⟨h.1,restrict_unit _ _ h.1 h.2⟩),?_,?_⟩
  · exact lintegral_mono_ae (hu.mono fun ω h ↦
      iInf_le_of_le _ (iInf_le_of_le (restrict_unit _ _ h.1 h.2) le_rfl))
  have h : (∫⁻ ω, (traceNet ω).energy (restrictFlow ω (θ (bonds ω))) ∂spatialLaw p 5) =
      ∫⁻ ω, latticeFlowEnergy (θ (bonds ω)) ∂spatialLaw p 5 :=
    lintegral_congr_ae (hu.mono fun ω h ↦ restrict_energy _ _ h.1)
  have hm : Measurable (fun ω ↦ latticeFlowEnergy (θ (bonds ω))) :=
    energy_measurable.comp (hθ.comp measurable_bonds)
  rw [h,← (shiftExperiment_tree p).lintegral_comp hm]
  have hb := (contraction p).trans_lt (finite_mean_energy p)
  rw [he] at hb
  exact hb

end BRW.Merged.OnTrace
