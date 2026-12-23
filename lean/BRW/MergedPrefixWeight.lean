module

public import BRW.SimplifiedDimerEndpointDecode
import all BRW.RecurrencePlanePrefixDensity

@[expose] public section

/-! Dec23 (3.3). Read the mass of one actual atom of μ_z, with
the ordered empty slot and without a formal step at that slot. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged
open Simplified Simplified.Dimer
open BRW.Recurrence.PlaneCutPrefix (specified)
open private field_mass from BRW.RecurrencePlanePrefixDensity
variable {d : ℕ} [NeZero d]

/-- The formal direction s is arbitrary. The finite spine has at least
one real step, so that this record occurs in the positive-length sum. -/
theorem endpoint_atom (p : CriticalOffspring) (c : EndpointCode d) (s : Dir d)
    (hl : 2 ≤ c.1.exitWord.length) :
    endpointMeasure p (position 0 (c.steps s) c.1.exitWord.dropLast) {c.record s} =
      ((2 * (d : ℝ≥0∞))⁻¹) ^ (c.1.parents.card - 1) *
        ∏ w ∈ c.1.parents, p.μ (c.1.degree w) := by
  let A := ({c.record s} : Set (SpineRecord d))
  let U := formalExitCylinder c.1 (c.steps s)
  have hA : MeasurableSet A := measurableSet_spineRecord_singleton _
  have hU : MeasurableSet U := (MeasurableSet.pi (finite_toSet _).countable
    fun _ _ ↦ measurableSet_singleton _).prod
    (MeasurableSet.pi (finite_toSet _).countable fun _ _ ↦ measurableSet_singleton _)
  let z := position 0 (c.steps s) c.1.exitWord.dropLast
  let F := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have he (X : Ord.Sample d) : (∑' b : EndpointCode d,
      (formalExitCylinder b.1 (b.steps s)).indicator (fun _ ↦
        if 2 ≤ b.1.exitWord.length ∧ position 0 (b.steps s) b.1.exitWord.dropLast = z
        then F (b.record s) else 0) X) = U.indicator (fun _ ↦ (1 : ℝ≥0∞)) X := by
    rw [tsum_eq_single c]
    · simp [hl,z,F,A,U]
    · intro b hb
      have hn : b.record s ∉ A := fun h ↦ hb (endpointCode_record_injective s h)
      simp [F,Set.indicator_of_notMem hn]
  have h := endpoint_formal_exit_integral p z s F (measurable_const.indicator hA)
  simp_rw [he] at h
  unfold F at h
  rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul,
    lintegral_indicator hU,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  exact h.trans ((vacant_formal_density p c.1 (c.steps s)).symm.trans
    (vacantCylinder_mass p c.1 (c.steps s)))

/-- An ordinary tree is fixed by all its real degrees and the incoming
steps of every nonroot particle. The root-only tree is included. -/
theorem ordinary_atom (p : CriticalOffspring) (V : Finset (List ℕ))
    (a : OffspringField) (hV : ∀ w, w ∈ V ↔ w ∈ ordinaryTree a) (δ : StepField d) :
    Ord.law p d {X | (∀ w, w ∈ V ↔ w ∈ ordinaryTree X.1) ∧
      ∀ w ∈ V, w ≠ [] → X.2 w = δ w} =
      ((2 * (d : ℝ≥0∞))⁻¹) ^ (V.card - 1) * ∏ w ∈ V, p.μ (a w) := by
  have root := (hV []).mpr (root_mem_ordinaryTree _)
  have eq : {X : Ord.Sample d | (∀ w, w ∈ V ↔ w ∈ ordinaryTree X.1) ∧
      ∀ w ∈ V, w ≠ [] → X.2 w = δ w} = specified V a ×ˢ specified (V.erase []) δ := by
    ext X
    constructor
    · rintro ⟨h,hδ⟩
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ hδ w (mem_erase.mp hw).2 (mem_erase.mp hw).1⟩
      change X.1 w = a w
      have hh (i : ℕ) : i < X.1 w ↔ i < a w := by
        have hc := (h (w ++ [i])).symm.trans (hV _)
        simpa only [child_mem_ordinaryTree,(h w).mp hw,(hV w).mp hw,true_and] using hc
      exact le_antisymm (le_of_not_gt fun e ↦ lt_irrefl _ ((hh _).mp e))
        (le_of_not_gt fun e ↦ lt_irrefl _ ((hh _).mpr e))
    · rintro ⟨h,hδ⟩
      refine ⟨fun w ↦ ?_,fun w hw hn ↦ hδ w (mem_erase.mpr ⟨hn,hw⟩)⟩
      induction w using List.reverseRecOn with
      | nil => simp [root]
      | append_singleton w i ih =>
        rw [hV, child_mem_ordinaryTree, child_mem_ordinaryTree, ← hV, ← ih]
        exact and_congr_right fun hw ↦ by rw [show X.1 w = a w from h w hw]
  simp only [eq, Ord.law, Measure.prod_prod, ordinaryLaw, edgeStepLaw, field_mass,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),stepLaw_singleton,
    prod_const, card_erase_of_mem root]
  push_cast
  ac_rfl

end BRW.Merged
