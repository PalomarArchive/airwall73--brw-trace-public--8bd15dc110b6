module

public import BRW.SimplifiedWindowLaw

@[expose] public section

/-! Disintegration on the original standard Borel sample. No countability
assumption is imposed on the complete public observation space. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Merged
open Simplified.Segment

variable {Ω O : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace O] {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : Ω → O}

theorem posterior_ae (ho : Measurable obs) {P : Ω → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condDistrib id obs μ (obs x), P y := by
  apply ae_of_ae_map (p := fun o ↦ ∀ᵐ y ∂condDistrib id obs μ o, P y) ho.aemeasurable
  apply Measure.ae_ae_of_ae_comp
  rwa [condDistrib_comp_map ho.aemeasurable aemeasurable_id,Measure.map_id]

theorem posterior_measurable (ho : Measurable obs) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, AEMeasurable f (condDistrib id obs μ (obs x)) := by
  filter_upwards [posterior_ae ho hf.ae_eq_mk] with x hx
  exact hf.measurable_mk.aemeasurable.congr (Filter.EventuallyEq.symm hx)

/-- A single measurable observation test is constant almost everywhere
under the posterior, at almost every original sample. -/
theorem posterior_test (μ : Measure Ω) [IsProbabilityMeasure μ] (ho : Measurable obs)
    {S : Set O} (hs : MeasurableSet S) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condDistrib id obs μ (obs x), obs x ∈ S ↔ obs y ∈ S := by
  have hm : MeasurableSet {z : O × Ω | z.1 ∈ S ↔ obs z.2 ∈ S} := by
    simp only [iff_iff_implies_and_implies, imp_iff_not_or, Set.ofPred_and, Set.ofPred_or]
    exact ((measurable_fst hs).compl.union ((ho.comp measurable_snd) hs)).inter
      (((ho.comp measurable_snd) hs).compl.union (measurable_fst hs))
  have h : ∀ᵐ z ∂(μ.map obs) ⊗ₘ condDistrib id obs μ, z.1 ∈ S ↔ obs z.2 ∈ S := by
    rw [compProd_map_condDistrib ho.aemeasurable aemeasurable_id,
      ae_map_iff (ho.prodMk measurable_id).aemeasurable hm]
    exact ae_of_all _ fun _ ↦ Iff.rfl
  exact ae_of_ae_map ho.aemeasurable (Measure.ae_ae_of_ae_compProd h)

/-- Transfer localized exchange to a single regular conditional probability,
allowing score readouts that are measurable only up to completion. -/
theorem posterior_exchange (ho : Measurable obs) {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (he : ∀ S : Set O, MeasurableSet S →
      (∫⁻ x in obs ⁻¹' S, f x ∂μ) = ∫⁻ x in obs ⁻¹' S, g x ∂μ) :
    ∀ᵐ x ∂μ, (∫⁻ y, f y ∂condDistrib id obs μ (obs x)) =
      ∫⁻ y, g y ∂condDistrib id obs μ (obs x) := by
  have hs := conditional_code_exchange μ ho measurable_id
    (F := fun z ↦ hf.mk f z.2) (G := fun z ↦ hg.mk g z.2)
    (hf.measurable_mk.comp measurable_snd) (hg.measurable_mk.comp measurable_snd)
    (fun S hS ↦ (lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk.symm)).trans
      ((he S hS).trans (lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk))))
  filter_upwards [ae_of_ae_map ho.aemeasurable hs,posterior_ae ho hf.ae_eq_mk,
    posterior_ae ho hg.ae_eq_mk] with x h h₁ h₂
  exact (lintegral_congr_ae h₁).trans (h.trans (lintegral_congr_ae h₂).symm)

end BRW.Merged
