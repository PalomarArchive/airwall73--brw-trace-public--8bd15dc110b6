module

public import BRW.SimplifiedDimerConfigurationSum
public import BRW.SimplifiedFiniteSpine
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! Comparison at an individual finite plane configuration in arbitrary
dimension. The endpoint law forgets the final direction; an ordinary
stopped tree with a prescribed formal exit reads that direction but none
of the offspring at the formal exit. This accounts for the factor 2d. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
open Recurrence
open BRW.Recurrence.PlaneCutPrefix (specified)
open private field_mass from BRW.RecurrencePlanePrefixDensity
open private PlaneCutPrefix.root_mem from BRW.RecurrencePlanePrefixDensity
variable {d : ℕ} [NeZero d]

/-- The finite-spine cylinder in the original field, forgetting the unused vacancy step. -/
def vacantCylinder (t : PlaneCutPrefix) (δ : StepField d) : Set (SpatialSample d) :=
  t.treeEvent ×ˢ specified (t.parents.erase []) δ

/-- The corresponding one-tree ordinary cylinder, including the prescribed physical step through the formal exit. -/
def formalExitCylinder (t : PlaneCutPrefix) (δ : StepField d) : Set (Ord.Sample d) :=
  specified t.parents t.degree ×ˢ specified t.steps δ

/-- Kernel mass of an endpoint plane configuration before reintroducing the step at its vacant slot. -/
theorem vacantCylinder_mass (p : CriticalOffspring) (t : PlaneCutPrefix) (δ : StepField d) :
    spatialLaw p d (vacantCylinder t δ) = ((2*(d:ℝ≥0∞))⁻¹)^(t.parents.card-1) * ∏ w∈t.parents, p.μ (t.degree w) := by
  simp only [vacantCylinder,spatialLaw,Measure.prod_prod,t.treeEvent_mass,edgeStepLaw,field_mass,stepLaw_singleton,prod_const,card_erase_of_mem (PlaneCutPrefix.root_mem t)]
  push_cast; ac_rfl

/-- The ordinary cylinder integrates out the entire continuation at the formal exit, including the family's size there. -/
theorem formalExitCylinder_mass (p : CriticalOffspring) (t : PlaneCutPrefix) (δ : StepField d) :
    Ord.law p d (formalExitCylinder t δ) = ((2*(d:ℝ≥0∞))⁻¹)^t.parents.card * ∏ w∈t.parents, p.μ (t.degree w) := by
  simp only [formalExitCylinder,Ord.law,Measure.prod_prod,ordinaryLaw,edgeStepLaw,field_mass,stepLaw_singleton,
    prod_const,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),t.steps_card]
  push_cast; ac_rfl

/-- At every individual ordered configuration the endpoint mass is exactly 2d times the ordinary stopped-tree mass with the given exit step. -/
theorem vacant_formal_density (p : CriticalOffspring) (t : PlaneCutPrefix) (δ : StepField d) :
    spatialLaw p d (vacantCylinder t δ) = 2*(d:ℝ≥0∞)*Ord.law p d (formalExitCylinder t δ) := by
  rw [vacantCylinder_mass,formalExitCylinder_mass]
  have hp := Finset.card_pos.mpr (show t.parents.Nonempty from ⟨[],PlaneCutPrefix.root_mem t⟩)
  let q : ℝ≥0∞ := 2*d
  have hq : q≠0 := mul_ne_zero (by norm_num) (by exact_mod_cast NeZero.ne d)
  have ht : q≠⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top d)
  have hc : (t.parents.card-1)+1=t.parents.card := by omega
  change q⁻¹^(t.parents.card-1)*_=q*(q⁻¹^t.parents.card*_)
  conv_rhs => rw [← hc]
  rw [pow_succ',← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel hq ht,one_mul]

omit [NeZero d] in
/-- On every actual finite-spine cylinder the endpoint owner has the site read from the prescribed internal steps. -/
theorem vacantCylinder_endpoint (t : PlaneCutPrefix) (δ : StepField d) {ω : SpatialSample d} (h : ω∈vacantCylinder t δ) :
    spatialSpine 0 ω (t.exitWord.length-1)=position 0 δ t.exitWord.dropLast := by
  have hreal := h.1.1
  let n := t.exitWord.length-1
  have ht : n+1=t.exitWord.length := by have := List.length_pos_iff.mpr t.exit_nonempty; dsimp [n]; omega
  have hs : spine ω.1 n=t.exitWord.dropLast := by
    have hh : spine ω.1 (n+1)=t.exitWord := ht ▸ hreal
    rw [← hh,spine,List.dropLast_concat]
  have hw : t.exitWord.dropLast∈t.parents := by
    apply (t.rootSide _).mpr
    have he := t.legal
    rw [← List.dropLast_append_getLast t.exit_nonempty] at he
    refine ⟨Descriptive.Tree.mem_of_append he,fun hp ↦ ?_⟩
    have := hp.length_le; simp only [List.length_dropLast] at this
    have := List.length_pos_iff.mpr t.exit_nonempty; omega
  have pos (w : List ℕ) (hw : w∈t.parents) : position 0 ω.2 w=position 0 δ w := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u k ih =>
      obtain ⟨hu,hn⟩ := (t.rootSide _).mp hw
      have hpar := (t.rootSide u).mpr ⟨Descriptive.Tree.mem_of_append hu,fun hp ↦ hn (hp.trans (List.prefix_append ..))⟩
      have he : ω.2 (u++[k])=δ (u++[k]) := h.2 (u++[k]) (mem_erase.mpr ⟨by simp,hw⟩)
      rw [position_child,position_child,ih hpar,he]
  change position 0 ω.2 (spine ω.1 n)=_
  rw [hs,pos _ hw]

end BRW.Simplified.Dimer
