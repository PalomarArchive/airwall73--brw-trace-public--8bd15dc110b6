module

public import BRW.MergedLowSplit
public import BRW.MergedSpineSteps
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Under the spatial law one may first draw the entire ray, then
independently every marked side trial with the same law. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal

namespace BRW.Merged.Low
open Five
open BRW.Five (spineAddress)
open private spineAddress_eq measurable_spineAddress measurable_sideAddress measurable_read_address
  from BRW.ProofEmptyBondOccupation

variable {d : ℕ}

def input (ω : SpatialSample d) : Rays d × (ℕ → Trial d) :=
  (directions ω.1.1 ω.2,fun n ↦ (ω.1.1 n,sides ω.1.1 (ω.1.2,ω.2) n))

def path (r : Rays d) : ℕ → Site d
  | 0 => 0
  | i+1 => path r i + dirVec (r i)

theorem path_eq (ω : SpatialSample d) (n : ℕ) :
    path (input ω).1 n = spatialSpine 0 ω n := by
  induction n with
  | zero => simp [path,spatialSpine,spine]
  | succ n ih =>
    rw [path,ih]
    simp only [input,directions,spineAddress_eq,spatialSpine,spine,position_child]

theorem measurable_path (n : ℕ) : Measurable (fun r : Rays d ↦ path r n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add ((measurable_of_countable (f := dirVec)).comp (measurable_pi_apply n))

variable [NeZero d]

theorem input_law (p : CriticalOffspring) :
    MeasurePreserving input (spatialLaw p d)
      ((rayLaw d).prod (BranchingProcess.fieldMeasure (trialLaw p d))) := by
  let f (m : Marks) (X : Ord.Sample d) := (directions m X.2,sides m X)
  have hf : Measurable (Function.uncurry f) := by
    refine (Measurable.of_eval fun n ↦ ?_).prodMk (Measurable.of_eval fun n ↦
      (Measurable.of_eval fun w ↦ ?_).prodMk (Measurable.of_eval fun w ↦ ?_))
    · exact measurable_read_address ((measurable_spineAddress (n+1)).comp measurable_fst)
        (measurable_snd.comp measurable_snd)
    · exact measurable_read_address ((measurable_sideAddress ⟨n,0⟩ w).comp measurable_fst)
        (measurable_fst.comp measurable_snd)
    · exact measurable_read_address ((measurable_sideAddress ⟨n,0⟩ w).comp measurable_fst)
        (measurable_snd.comp measurable_snd)
  let μ := BranchingProcess.fieldMeasure (ι := ℕ) p.markedLaw.toMeasure
  have hs : MeasurePreserving (fun u : Marks × Ord.Sample d ↦ (u.1,f u.1 u.2))
      (μ.prod (Ord.law p d)) (μ.prod ((rayLaw d).prod (BranchingProcess.fieldMeasure (Ord.law p d)))) :=
    (MeasurePreserving.id μ).skew_product hf (ae_of_all _ fun m ↦ (split p m).map_eq)
  exact (separate p.markedLaw.toMeasure (Ord.law p d) (rayLaw d)).comp
    (hs.comp (measurePreserving_prodAssoc _ _ _))

theorem ray_marginal (p : CriticalOffspring) (n : ℕ) (z : Site d) :
    rayLaw d {r | path r n = z} = srwMass n 0 z := by
  have h : MeasurePreserving (fun ω ↦ (input ω).1) (spatialLaw p d) (rayLaw d) :=
    measurePreserving_fst.comp (input_law p)
  have hm : MeasurableSet {r : Rays d | path r n = z} :=
    measurableSet_eq_fun (measurable_path n) measurable_const
  rw [← h.measure_preimage hm.nullMeasurableSet,← spine_marginal p]
  simp only [Set.preimage_ofPred_eq,path_eq]

end BRW.Merged.Low
