module

public import BRW.MergedStarDraw
public import Mathlib.Probability.Kernel.CondDistrib
import all BRW.ProofCutIntensity

@[expose] public section

/-! A regular conditional probability for the entire spine with its
actual random matching. Its counting measure agrees almost everywhere
with the intensity constructed separately at each level. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

namespace BRW.Merged.Star
open Cut Five
open BRW.Cut (sampleCode codedObservation codedMark levelLaw spineCutIntensity)
open private measurable_sampleCode measurable_codedMark condKernel_fibre spineCutIntensity_represents
  spineCutIntensity_rootNormalized from BRW.ProofCutIntensity

attribute [local instance] Cut.cutIntensitySiteBorel Cut.cutIntensityNameBorel
  Cut.cutIntensityTerminalTopology Cut.cutIntensityTerminalSpace Cut.cutIntensityTerminalBorel
  Cut.cutIntensityTerminalPolish Cut.cutIntensityCodeBorel Cut.cutIntensityTerminalNonempty

variable [ambientStar : StarDimension]

set_option synthInstance.maxSize 1024

local instance : Nonempty Sample :=
  ⟨(((fun _ ↦ ⟨1,0⟩),fun _ ↦ 0),fun _ ↦ (0,true)),(fun _ ↦ 0),fun _ ↦ ∅⟩

/-- All levels share this single conditional sample. -/
def posterior (p : CriticalOffspring) (D : Observations starDim) : Measure Sample :=
  condDistrib id publicData (law p) D

instance (p : CriticalOffspring) (D : Observations starDim) :
    IsProbabilityMeasure (posterior p D) := by unfold posterior; infer_instance

theorem post_ae {p : CriticalOffspring} {P : Sample → Prop} (h : ∀ᵐ x ∂law p, P x) :
    ∀ᵐ D ∂observationLaw p, ∀ᵐ x ∂posterior p D, P x := by
  rw [← (observed_law p).map_eq]
  apply Measure.ae_ae_of_ae_comp (κ := condDistrib id publicData (law p))
  rwa [condDistrib_comp_map measurable_publicData.aemeasurable aemeasurable_id,Measure.map_id]

private theorem level_projection (p : CriticalOffspring) (n : ℕ) :
    ∀ᵐ D ∂observationLaw p, (levelLaw p n).condKernel D =
      (posterior p D).map (sampleCode n) := by
  have h := condDistrib_comp (μ := law p) measurable_publicData.aemeasurable
    aemeasurable_id (measurable_sampleCode n)
  rw [(observed_law p).map_eq] at h
  have he : condDistrib (sampleCode n ∘ id) publicData (law p) =
      (levelLaw p n).condKernel := by
    rw [condDistrib]
    rfl
  rw [he] at h
  filter_upwards [h] with D hd
  rw [hd, Kernel.map_apply _ (measurable_sampleCode n)]
  rfl

theorem posterior_data (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ᵐ x ∂posterior p D, publicData x = D := by
  filter_upwards [level_projection p 0,condKernel_fibre p 0] with D he hf
  rw [he] at hf
  exact ae_of_ae_map (measurable_sampleCode 0).aemeasurable hf

def intensity (p : CriticalOffspring) := spineCutIntensity p

theorem represents (p : CriticalOffspring) :
    RepresentsCutIntensity p (observationLaw p) (intensity p) :=
  spineCutIntensity_represents p

theorem normalized (p : CriticalOffspring) :
    RootNormalized (observationLaw p) (intensity p) :=
  spineCutIntensity_rootNormalized p

theorem intensity_eq (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, intensity p D =
      Measure.sum (fun n ↦ (posterior p D).map (mark n)) := by
  filter_upwards [ae_all_iff.mpr (level_projection p)] with D h
  unfold intensity spineCutIntensity
  congr 1
  funext n
  rw [h,Measure.map_map measurable_codedMark (measurable_sampleCode n)]
  rfl

end BRW.Merged.Star
