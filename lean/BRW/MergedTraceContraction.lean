module

public import BRW.MergedTraceProjection

@[expose] public section

/-! The second conditioning preserves divergence, and contracts
the total mean energy including the finite core. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Merged.OnTrace
open Simplified

variable (p : CriticalOffspring)

theorem divergence_ae :
    ∀ᵐ t ∂shiftExperiment p, ∀ x,
      latticeDivergence (projected p t) x = if x = 0 then 1 else 0 := by
  refine ae_all_iff.mpr fun x ↦ ?_
  let c : ℝ := if x = 0 then 1 else 0
  let f (i : Fin 5) := coordinate p x i
  let g (i : Fin 5) := coordinate p (x-unit i) i
  have hf (i) : Integrable (f i) (shiftExperiment p) := integrable p x i
  have hg (i) : Integrable (g i) (shiftExperiment p) := integrable p (x-unit i) i
  have hu : (∑ i, (f i - g i)) =ᵐ[shiftExperiment p] (fun _ ↦ c) := by
    filter_upwards [conditionalSpineFlow_unit p] with t ht
    simpa only [Finset.sum_apply,Pi.sub_apply,latticeDivergence,f,g,coordinate,c] using ht x
  have he := condExp_congr_ae (m := info) hu
  rw [condExp_const info_le c] at he
  have hsum := condExp_finsetSum (s := (univ : Finset (Fin 5))) (fun i _ ↦ (hf i).sub (hg i)) info
  have hcoord := ae_all_iff.mpr fun i ↦ condExp_sub (hf i) (hg i) info
  filter_upwards [he,hsum,hcoord] with t ht hs hd
  calc
    _ = ∑ i, (shiftExperiment p)[f i - g i | info] t := sum_congr rfl fun i _ ↦ (hd i).symm
    _ = _ := by simpa only [Finset.sum_apply] using hs.symm.trans ht

theorem energy_measurable : Measurable latticeFlowEnergy := by
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.tsum fun x ↦ ?_
  exact ENNReal.measurable_ofReal.comp
    (((measurable_pi_apply i).comp (measurable_pi_apply x)).pow_const 2)

theorem energy_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → LatticeCurrent} (hf : Measurable F) :
    (∫⁻ t, latticeFlowEnergy (F t) ∂μ) =
      ∑ i, ∑' x, ∫⁻ t, ENNReal.ofReal (F t x i ^ 2) ∂μ := by
  have hm (i : Fin 5) (x : Site 5) :
      Measurable (fun t ↦ ENNReal.ofReal (F t x i ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hf)).pow_const 2)
  unfold latticeFlowEnergy
  rw [lintegral_finsetSum _ (fun i _ ↦ Measurable.tsum (hm i))]
  exact sum_congr rfl fun i _ ↦ lintegral_tsum fun x ↦ (hm i x).aemeasurable

theorem contraction :
    (∫⁻ t, latticeFlowEnergy (projected p t) ∂shiftExperiment p) ≤
    ∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p := by
  obtain ⟨θ,hθ,he⟩ := factorization p
  have hp : Measurable (projected p) := he.symm ▸ (hθ.comp measurable_seen)
  have hq := (flow_is_unit p).1.mono measurable_shiftObservation.comap_le le_rfl
  rw [energy_integral _ hp,energy_integral _ hq]
  refine sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun x ↦ ?_
  have h := conditional_square_on info_le MeasurableSet.univ (integrable p x i)
  simp only [Measure.restrict_univ,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow
    (abs_nonneg _),sq_abs] at h
  exact h

end BRW.Merged.OnTrace
