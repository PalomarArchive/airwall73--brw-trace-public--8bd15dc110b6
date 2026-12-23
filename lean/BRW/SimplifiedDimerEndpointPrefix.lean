module

public import BRW.SimplifiedDimerVacancy
public import BRW.RecurrencePrefixEnumeration
import all BRW.SimplifiedFiniteSpine

@[expose] public section

/-! Endpoint disintegration at the particle level in arbitrary dimension.
The code records every real offspring and step, but has no coordinate
for the step of the hidden formal exit. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Recurrence
open BRW.Recurrence.PlaneCutPrefix (specified)
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
variable {d : ℕ} [NeZero d]

/-- A complete plane endpoint genealogy with exactly the real step coordinates. -/
abbrev EndpointCode (d : ℕ) := (t : PlaneCutPrefix) × (↥(t.parents.erase []) → Dir d)

/-- Supply the formal exit direction without changing any observed particle step. -/
def EndpointCode.steps (c : EndpointCode d) (s : Dir d) (w : List ℕ) : Dir d :=
  if h : w∈c.1.parents.erase [] then c.2 ⟨_,h⟩ else s

/-- Full original spatial record of this code, independent of the auxiliary direction at the unused slot. -/
def EndpointCode.record (c : EndpointCode d) (s : Dir d) : SpineRecord d where
  emptySlot := c.1.exitWord
  particles w := if w∈c.1.parents then .inr (position 0 (c.steps s) w) else .inl ()

omit [NeZero d] in
/-- The unsampled slot always receives the one prescribed formal step, even if the same lattice bond occurs elsewhere. -/
theorem EndpointCode.exit_step (c : EndpointCode d) (s : Dir d) : c.steps s c.1.exitWord=s := by
  have hn : c.1.exitWord∉c.1.parents := fun h ↦ ((c.1.rootSide _).mp h).2 (List.prefix_refl _)
  simp [steps,hn]

omit [NeZero d] in
/-- Occupation of this complete cylinder under the finite-spine law ignores the supplied step at its slot. -/
theorem EndpointCode.mem_vacant (c : EndpointCode d) (s : Dir d) (ω : SpatialSample d) :
    ω∈vacantCylinder c.1 (c.steps s) ↔ ω.1∈c.1.treeEvent ∧ ∀ i : ↥(c.1.parents.erase []), ω.2 i.val=c.2 i := by
  change (_ ∧ _) ↔ _
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_,fun h w hw ↦ ?_⟩
  · simpa [steps,i.property] using h i.val i.property
  · change ω.2 w=c.steps s w
    have hmem : w∈c.1.parents.erase [] := hw
    rw [steps,dite_eq_left hmem]; exact h ⟨w,hmem⟩

/-- At each depth the endpoint has a unique finite, direction-decorated real prefix, simultaneously almost surely. -/
theorem endpointCode_partition (p : CriticalOffspring) (s : Dir d) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ n, ∃! c : EndpointCode d, c.1.exitWord.length=n+1 ∧ ω∈vacantCylinder c.1 (c.steps s) := by
  filter_upwards [spatial_spine_root_sides_finite_ae p d] with ω hf n
  obtain ⟨t,⟨hl,ht⟩,hu⟩ := PlaneCutPrefix.existsUnique_of_finite ω.1 n (hf n)
  let c : EndpointCode d := ⟨t,fun i ↦ ω.2 i.val⟩
  refine ⟨c,⟨hl,(c.mem_vacant s ω).mpr ⟨ht,fun _ ↦ rfl⟩⟩,?_⟩
  rintro ⟨a,f⟩ ⟨ha,hf⟩
  obtain ⟨h₁,h₂⟩ := (EndpointCode.mem_vacant ⟨a,f⟩ s ω).mp hf
  obtain rfl := hu a ⟨ha,h₁⟩
  exact congrArg (Sigma.mk a) (funext fun i ↦ (h₂ i).symm)

omit [NeZero d] in
/-- On its cylinder the complete original marked-slot record and its endpoint site agree with the decoded data. -/
theorem EndpointCode.actual (c : EndpointCode d) (s : Dir d) {ω : SpatialSample d} (n : ℕ)
    (hl : c.1.exitWord.length=n+1) (h : ω∈vacantCylinder c.1 (c.steps s)) :
    truncateSpine n ω=c.record s ∧ spatialSpine 0 ω n=position 0 (c.steps s) c.1.exitWord.dropLast := by
  have hs : spine ω.1 (n+1)=c.1.exitWord := hl ▸ h.1.1
  have pos (w : List ℕ) (hw : w∈c.1.parents) : position 0 ω.2 w=position 0 (c.steps s) w := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u k ih =>
      obtain ⟨he,hn⟩ := (c.1.rootSide _).mp hw
      have hu := (c.1.rootSide u).mpr ⟨Descriptive.Tree.mem_of_append he,fun hp ↦ hn (hp.trans (List.prefix_append ..))⟩
      rw [position_child,position_child,ih hu,h.2 _ (mem_erase.mpr ⟨by simp,hw⟩)]
  refine ⟨congrArg₂ SpineRecord.mk hs (funext fun w ↦ ?_),?_⟩
  · by_cases hw : w∈c.1.parents
    · simp [hs,hw,(c.1.rootSide_exact h.1 w).mp hw,pos w hw]
    · simp [hs,hw,mt (c.1.rootSide_exact h.1 w).mpr hw]
  · simpa only [hl,Nat.add_sub_cancel] using vacantCylinder_endpoint c.1 (c.steps s) h

/-- Every nonnegative measurable test of the entire endpoint record has density 2d against ordinary trees stopped at the prescribed hidden exit. -/
theorem endpoint_formal_exit_integral (p : CriticalOffspring) (z : Site d) (s : Dir d)
    (F : SpineRecord d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ Y, F Y ∂endpointMeasure p z) = 2*(d:ℝ≥0∞) *
      ∫⁻ X, ∑' c : EndpointCode d, (formalExitCylinder c.1 (c.steps s)).indicator (fun _ ↦
        if 2≤c.1.exitWord.length ∧ position 0 (c.steps s) c.1.exitWord.dropLast=z then F (c.record s) else 0) X ∂Ord.law p d := by
  let μ := spatialLaw p d
  let K (c : EndpointCode d) := vacantCylinder c.1 (c.steps s)
  let O (c : EndpointCode d) := formalExitCylinder c.1 (c.steps s)
  let atZ (c : EndpointCode d) := position 0 (c.steps s) c.1.exitWord.dropLast=z
  let H (n : ℕ) (c : EndpointCode d) := if c.1.exitWord.length=n+2 ∧ atZ c then F (c.record s) else 0
  have hK (c) : MeasurableSet (K c) := c.1.measurableSet_treeEvent.prod (MeasurableSet.pi (finite_toSet _).countable fun _ _ ↦ measurableSet_singleton _)
  have hO (c) : MeasurableSet (O c) := (MeasurableSet.pi (finite_toSet _).countable fun _ _ ↦ measurableSet_singleton _).prod
    (MeasurableSet.pi (finite_toSet _).countable fun _ _ ↦ measurableSet_singleton _)
  have per (n : ℕ) : (∫⁻ ω in {ω : SpatialSample d | spatialSpine 0 ω (n+1)=z}, F (truncateSpine (n+1) ω) ∂μ) =
      ∑' c, μ (K c)*H n c := by
    rw [← lintegral_indicator (measurableSet_endpoint _ _)]
    have ha : ∀ᵐ ω ∂μ, {w : SpatialSample d | spatialSpine 0 w (n+1)=z}.indicator (fun w ↦ F (truncateSpine (n+1) w)) ω =
        ∑' c, (K c).indicator (fun _ ↦ H n c) ω := by
      filter_upwards [endpointCode_partition p s] with ω hw
      obtain ⟨c,⟨hl,hc⟩,hu⟩ := hw (n+1)
      rw [tsum_eq_single c]
      · have hh := c.actual s _ hl hc
        simp [Set.indicator_apply,hh.1,hh.2,H,hl,atZ,show ω∈K c from hc]
      · intro b hb
        by_cases hk : ω∈K b
        · have hn : b.1.exitWord.length≠n+2 := fun hh ↦ hb (hu _ ⟨hh,hk⟩)
          simp [H,hn,hk]
        · simp [hk]
    rw [lintegral_congr_ae ha,lintegral_tsum (fun c ↦ (measurable_const.indicator (hK c)).aemeasurable)]
    exact tsum_congr fun c ↦ by rw [lintegral_indicator (hK c),lintegral_const,Measure.restrict_apply_univ,mul_comm]
  rw [endpointMeasure,lintegral_sum_measure]
  have allDepths : (∑' n : ℕ, ∫⁻ Y, F Y ∂(μ.restrict {ω | spatialSpine 0 ω (n+1)=z}).map (truncateSpine (n+1))) =
      ∑' n, ∑' c, μ (K c)*H n c := tsum_congr fun n ↦ (lintegral_map hF (measurable_truncateSpine (n+1))).trans (per n)
  rw [allDepths]
  rw [ENNReal.tsum_comm,lintegral_tsum (fun c ↦ (measurable_const.indicator (hO c)).aemeasurable),← ENNReal.tsum_mul_left]
  apply tsum_congr; intro c
  rw [lintegral_indicator (hO c),lintegral_const,Measure.restrict_apply_univ]
  by_cases hl : 2≤c.1.exitWord.length
  · have he : c.1.exitWord.length=c.1.exitWord.length-2+2 := by omega
    rw [tsum_eq_single (c.1.exitWord.length-2)]
    · simp only [H,he.symm,hl,true_and,atZ]
      rw [show μ (K c)=2*(d:ℝ≥0∞)*Ord.law p d (O c) from vacant_formal_density ..]; ac_rfl
    · intro n hn; have : c.1.exitWord.length≠n+2 := by omega
      simp [H,this]
  · have ne (n : ℕ) : c.1.exitWord.length≠n+2 := by omega
    simp [H,ne,hl]

end BRW.Simplified.Dimer
