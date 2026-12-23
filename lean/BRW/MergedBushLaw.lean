module

public import BRW.ProofEmptyBondOccupation
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Genealogies in different bushes. Encode the marked spine family
together with all the ordinary descendant fields, numbering the side
children in increasing order after skipping the continuing child. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace BRW.Merged.Bushes
open Five
open BRW.Five (sideAddress SideIndex)
open private sideAddress_injective readBlocks_preserving measurable_sideAddress measurable_read_address
  from BRW.ProofEmptyBondOccupation

abbrev Data := MarkedFamily × (ℕ → OffspringField)

def law (p : CriticalOffspring) : Measure Data :=
  p.markedLaw.toMeasure.prod (BranchingProcess.fieldMeasure (ordinaryLaw p))

instance (p : CriticalOffspring) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

def data (g : KestenSample) (n : ℕ) : Data :=
  (g.1 n,fun j w ↦ g.2 (sideAddress g.1 ⟨n,j⟩ w))

private theorem restrict {I X : Type*} (F : Finset I) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    MeasurePreserving (fun u : I → X ↦ fun i : F ↦ u i.val)
      (BranchingProcess.fieldMeasure P) (Measure.pi (fun _ : F ↦ P)) := by
  refine ⟨Measurable.of_eval (fun _ ↦ measurable_pi_apply _),?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

theorem paired {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun u : (I → A) × (I → B) ↦ fun i ↦ (u.1 i,u.2 i))
      ((BranchingProcess.fieldMeasure μ).prod (BranchingProcess.fieldMeasure ν))
      (BranchingProcess.fieldMeasure (μ.prod ν)) := by
  let f (u : (I → A) × (I → B)) (i : I) := (u.1 i,u.2 i)
  have hm : Measurable f := Measurable.of_eval fun i ↦
    ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
  refine ⟨hm,Measure.eq_infinitePi _ (fun F T hT ↦ ?_)⟩
  rw [Measure.map_apply hm (.pi F.countable_toSet fun i _ ↦ hT i)]
  have he : MeasurePreserving (fun u : (I → A) × (I → B) ↦ fun i : F ↦ f u i.val)
      ((BranchingProcess.fieldMeasure μ).prod (BranchingProcess.fieldMeasure ν))
      (Measure.pi (fun _ : F ↦ μ.prod ν)) :=
    ((measurePreserving_arrowProdEquivProdArrow A B F (fun _ ↦ μ)
    (fun _ ↦ ν)).symm (MeasurableEquiv.arrowProdEquivProdArrow A B F)).comp
      ((restrict F μ).prod (restrict F ν))
  have heq : f ⁻¹' ((F : Set I).pi T) =
      (fun u : (I → A) × (I → B) ↦ fun i : F ↦ f u i.val) ⁻¹'
      Set.univ.pi (fun i : F ↦ T i.val) := by ext; simp [Set.mem_pi]
  rw [heq,he.measure_preimage (.nullMeasurableSet (.univ_pi fun i : F ↦ hT i.val)),Measure.pi_pi,
    Finset.univ_eq_attach,Finset.prod_attach _ (fun i ↦ (μ.prod ν) (T i))]

theorem data_law (p : CriticalOffspring) :
    MeasurePreserving data (kestenLaw p) (BranchingProcess.fieldMeasure (law p)) := by
  let f (m : ℕ → MarkedFamily) (c : OffspringField) (n j : ℕ) (w : List ℕ) :=
    c (sideAddress m ⟨n,j⟩ w)
  have hf : Measurable (Function.uncurry f) := by
    refine Measurable.of_eval fun n ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun w ↦ ?_
    exact measurable_read_address (Y := fun g : KestenSample ↦ g.2)
      ((measurable_sideAddress ⟨n,j⟩ w).comp measurable_fst)
      measurable_snd
  have hp (m : ℕ → MarkedFamily) :
      MeasurePreserving (f m) (ordinaryLaw p)
        (BranchingProcess.fieldMeasure (BranchingProcess.fieldMeasure (ordinaryLaw p))) := by
    have h := readBlocks_preserving p.μ.toMeasure
      (fun q : SideIndex × List ℕ ↦ sideAddress m q.1 q.2) (sideAddress_injective m)
    have h' := readBlocks_preserving (ordinaryLaw p)
      (fun q : ℕ × ℕ ↦ (⟨q.1,q.2⟩ : SideIndex)) (by
        rintro ⟨a,b⟩ ⟨c,d⟩ h
        simpa using h)
    exact h'.comp h
  have hs := (MeasurePreserving.id
    (BranchingProcess.fieldMeasure (ι := ℕ) p.markedLaw.toMeasure)).skew_product hf
      (ae_of_all _ fun m ↦ (hp m).map_eq)
  exact (paired p.markedLaw.toMeasure (BranchingProcess.fieldMeasure (ordinaryLaw p))).comp hs

theorem data_marginal (p : CriticalOffspring) (i : ℕ) :
    MeasurePreserving (fun g ↦ data g i) (kestenLaw p) (law p) :=
  (measurePreserving_eval_infinitePi (fun _ ↦ law p) i).comp (data_law p)

theorem data_independent (p : CriticalOffspring) :
    iIndepFun (fun i g ↦ data g i) (kestenLaw p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ (data_marginal p i).measurable),
    (data_law p).map_eq]
  exact congrArg Measure.infinitePi (funext fun i ↦ (data_marginal p i).map_eq.symm)

end BRW.Merged.Bushes
