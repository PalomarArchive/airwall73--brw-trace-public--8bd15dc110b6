module

public import BRW.MergedPattern
import all BRW.RecurrenceBlocks

@[expose] public section

/-! Exact probabilities of simultaneous three-step patterns, on arbitrary
finite sets of trials. The step addresses depend on the spine families,
but conditional on those families the selected addresses are distinct. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Recurrence Simplified.Dimer
open BRW.Recurrence (every)
open private level_injective address_injective spine_injective address_measurable eval_at read_field
  restrictBlocks_injective measurable_every field_every from BRW.RecurrenceBlocks

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d) (k : ℕ)

def patternMass (p : CriticalOffspring) (d k : ℕ) :=
  ((k : ℝ≥0∞) * p.μ k)^2 * (((2*d : ℕ) : ℝ≥0∞)⁻¹)^(2*k+1)

theorem pattern_probability (F : Finset ℕ) :
    MeasurableSet {ω | ∀ m ∈ F, pattern hd k m ω} ∧
    spatialLaw p d {ω | ∀ m ∈ F, pattern hd k m ω} = (patternMass p d k)^F.card := by
  let fam := fun (g : KestenSample) (q : F × Bool) ↦ g.1 (blockLevel q.1.val q.2)
  let steps := fun (g : KestenSample) (X : StepField d) (q : F × StepSlot k) ↦
    X (blockAddress g q.1.val q.2)
  have hf : MeasurePreserving fam (kestenLaw p) (BranchingProcess.fieldMeasure p.markedLaw.toMeasure) :=
    (read_field p.markedLaw.toMeasure _ (level_injective.comp (restrictBlocks_injective F))).comp
      measurePreserving_fst
  have hs : Measurable (Function.uncurry steps) :=
    Measurable.of_eval fun q ↦ eval_at _ _ ((address_measurable _ _).comp measurable_fst) measurable_snd
  have h (g : KestenSample) : MeasurePreserving (steps g) (edgeStepLaw d)
      (BranchingProcess.fieldMeasure (stepLaw d)) :=
    read_field _ _ ((address_injective g).comp (restrictBlocks_injective F))
  have hfd := hf.skew_product hs (ae_of_all _ fun g ↦ (h g).map_eq)
  let B := (every (F × Bool) {x : MarkedFamily | x.1=k}) ×ˢ
    (every (F × StepSlot k) {transverse hd})
  have hB : MeasurableSet B :=
    (measurable_every _ (Set.to_countable _).measurableSet).prod
      (measurable_every _ (measurableSet_singleton _))
  have he : {ω | ∀ m ∈ F, pattern hd k m ω} =
      (fun ω : SpatialSample d ↦ (fam ω.1, steps ω.1 ω.2)) ⁻¹' B := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,B,Set.mem_prod,every,Set.mem_pi,Set.mem_univ,
      forall_const,Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun q ↦ (h q.1.val q.1.property).1 q.2,
      fun q ↦ (h q.1.val q.1.property).2 q.2⟩,fun ⟨u,v⟩ m hm ↦
      ⟨fun r ↦ u (⟨m,hm⟩,r),fun s ↦ v (⟨m,hm⟩,s)⟩⟩
  rw [he]
  refine ⟨hfd.measurable hB,(hfd.measure_preimage hB.nullMeasurableSet).trans ?_⟩
  simp only [B,Measure.prod_prod,field_every,p.marked_size_mass,stepLaw_singleton,
    StepSlot,Fintype.card_prod,Fintype.card_coe,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fin,patternMass,mul_pow,← pow_mul]
  simp only [Nat.mul_comm F.card]

theorem trial_words_injective (F : Finset ℕ) (g : KestenSample) :
    Function.Injective (fun q : F × Bool ↦ spine g (blockLevel q.1.val q.2)) :=
  (spine_injective g).comp (level_injective.comp (restrictBlocks_injective F))

end BRW.Merged
