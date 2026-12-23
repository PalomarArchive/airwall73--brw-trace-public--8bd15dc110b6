module

public import BRW.MergedBushLaw
public import BRW.OrdinarySpatial
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Split the spatial sample into the spine increments and the family
marks paired with the first side tree at each generation. If a family
has no side child its unused field is still sampled. -/

noncomputable section
open MeasureTheory LatticeProb

namespace BRW.Merged.Low
open Five
open BRW.Five (stepAddress sideAddress SideIndex spineAddress)
open private readBlocks_preserving splitField_preserving stepAddress_injective sideAddress_injective
  from BRW.ProofEmptyBondOccupation

abbrev Rays (d : ℕ) := ℕ → Dir d
abbrev Marks := ℕ → MarkedFamily
abbrev Trial (d : ℕ) := MarkedFamily × Ord.Sample d

def rayLaw (d : ℕ) [NeZero d] : Measure (Rays d) :=
  BranchingProcess.fieldMeasure (stepLaw d)

def trialLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (Trial d) :=
  p.markedLaw.toMeasure.prod (Ord.law p d)

instance (d : ℕ) [NeZero d] : IsProbabilityMeasure (rayLaw d) := by
  unfold rayLaw
  infer_instance

instance (p : CriticalOffspring) (d : ℕ) [NeZero d] : IsProbabilityMeasure (trialLaw p d) := by
  unfold trialLaw
  infer_instance

theorem separate {I A B R : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace R]
    (μ : Measure A) (ν : Measure B) (ρ : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun u : (I → A) × (R × (I → B)) ↦ (u.2.1,fun i ↦ (u.1 i,u.2.2 i)))
      ((BranchingProcess.fieldMeasure μ).prod (ρ.prod (BranchingProcess.fieldMeasure ν)))
      (ρ.prod (BranchingProcess.fieldMeasure (μ.prod ν))) := by
  let α := BranchingProcess.fieldMeasure (ι := I) μ
  let β := BranchingProcess.fieldMeasure (ι := I) ν
  have hs : MeasurePreserving Prod.swap (α.prod ρ) (ρ.prod α) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact ((MeasurePreserving.id ρ).prod (Bushes.paired μ ν)).comp
    ((measurePreserving_prodAssoc ρ α β).comp
      ((hs.prod (MeasurePreserving.id β)).comp
        ((measurePreserving_prodAssoc α ρ β).symm MeasurableEquiv.prodAssoc)))

variable {d : ℕ} [NeZero d]

def directions (m : Marks) (δ : StepField d) : Rays d :=
  fun n ↦ δ (spineAddress m (n+1))

def sides (m : Marks) (X : Ord.Sample d) (n : ℕ) : Ord.Sample d :=
  (fun w ↦ X.1 (sideAddress m ⟨n,0⟩ w),fun w ↦ X.2 (sideAddress m ⟨n,0⟩ w))

theorem split (p : CriticalOffspring) (m : Marks) :
    MeasurePreserving (fun X : Ord.Sample d ↦ (directions m X.2,sides m X))
      (Ord.law p d) ((rayLaw d).prod (BranchingProcess.fieldMeasure (Ord.law p d))) := by
  let e (q : ℕ × List ℕ) : SideIndex × List ℕ := (⟨q.1,0⟩,q.2)
  have hi : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    simpa [e] using h
  have ho := readBlocks_preserving p.μ.toMeasure
    (fun q ↦ sideAddress m (e q).1 (e q).2) ((sideAddress_injective m).comp hi)
  have hs := splitField_preserving (stepLaw d) (stepAddress m) (stepAddress_injective m)
  have ht := readBlocks_preserving (stepLaw d) e hi
  exact (separate (I := ℕ) (ordinaryLaw p) (edgeStepLaw d) (rayLaw d)).comp
    (ho.prod (((MeasurePreserving.id (rayLaw d)).prod ht).comp hs))

end BRW.Merged.Low
