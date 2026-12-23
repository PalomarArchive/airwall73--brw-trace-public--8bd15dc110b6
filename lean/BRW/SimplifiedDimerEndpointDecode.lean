module

public import BRW.SimplifiedDimerPointedLaw
public import BRW.ProofGluingReconstruction
import all BRW.SimplifiedFiniteSpine
import all BRW.ProofGluingReconstruction

@[expose] public section

/-! Decoding the complete particle fields from the original spatial
endpoint record. The formal step is prescribed separately and the unused
descendant arrays never enter the reconstruction. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Recurrence
open private measurable_particle from BRW.SimplifiedFiniteSpine
open private directionVector_injective from BRW.ProofGluingReconstruction
variable {d : ℕ} [NeZero d]

/-- The real degrees read exactly their legal ordered children, counting the vacant slot as a child. -/
theorem plane_child_slots (t : PlaneCutPrefix) {u : List ℕ} (hu : u∈t.parents) (k : ℕ) :
    k<t.degree u ↔ u++[k]∈t.parents ∨ u++[k]=t.exitWord := by
  have hp := (t.rootSide _).mp hu
  have ch := child_mem_ordinaryTree t.degree u k
  constructor
  · intro hk
    have h := ch.mpr ⟨hp.1,hk⟩
    by_cases hs : t.exitWord <+: u++[k]
    · exact .inr (((List.prefix_concat_iff.mp hs).resolve_right hp.2).symm)
    · exact .inl ((t.rootSide _).mpr ⟨h,hs⟩)
  · rintro (h | he)
    · exact (ch.mp ((t.rootSide _).mp h).1).2
    · exact (ch.mp (he ▸ t.legal)).2

omit [NeZero d] in
/-- Finite spatial records, including all absent word coordinates, are measurable points. -/
theorem measurableSet_spineRecord_singleton (R : SpineRecord d) : MeasurableSet ({R} : Set (SpineRecord d)) := by
  have hh : ({R} : Set (SpineRecord d)) = {U | Encodable.encode U.emptySlot=Encodable.encode R.emptySlot} ∩
      ⋂ w, {U | U.particles w=R.particles w} := by
    ext U; simp only [Set.mem_singleton_iff,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Encodable.encode_inj]
    constructor
    · rintro rfl; exact ⟨rfl,fun _ ↦ rfl⟩
    · rcases U with ⟨u,f⟩; rcases R with ⟨r,g⟩
      rintro ⟨h,k⟩; exact congrArg₂ SpineRecord.mk h (funext k)
  rw [hh]
  have hk : Measurable (fun U : SpineRecord d ↦ Encodable.encode U.emptySlot) := measurable_fst.comp (comap_measurable _)
  have hs (v : Unit ⊕ Site d) : MeasurableSet ({v} : Set (Unit ⊕ Site d)) := by
    cases v with
    | inl k => simpa only [Set.image_singleton] using (show MeasurableSet ((Sum.inl : Unit → Unit ⊕ Site d) '' {k}) from (measurableSet_singleton k).inl_image)
    | inr x => simpa only [Set.image_singleton] using (show MeasurableSet ((Sum.inr : Site d → Unit ⊕ Site d) '' {x}) from (measurableSet_singleton x).inr_image)
  exact (hk (measurableSet_singleton _)).inter (.iInter fun w ↦ measurable_particle w (hs (R.particles w)))

omit [NeZero d] in
/-- The native endpoint record determines all its real degrees and real directions, even if several particles have identical sites. -/
theorem endpointCode_record_injective (s : Dir d) : Function.Injective (fun c : EndpointCode d ↦ c.record s) := by
  rintro ⟨t,δ⟩ ⟨u,η⟩ h
  let c : EndpointCode d := ⟨t,δ⟩
  let b : EndpointCode d := ⟨u,η⟩
  have hs : t.exitWord=u.exitWord := congrArg SpineRecord.emptySlot h
  have fields (w) : (c.record s).particles w=(b.record s).particles w := congrFun (congrArg SpineRecord.particles h) w
  have mem (w) : w∈t.parents ↔ w∈u.parents := by
    have hw := fields w
    change (if w∈t.parents then Sum.inr (position 0 (c.steps s) w) else Sum.inl ()) = (if w∈u.parents then Sum.inr (position 0 (b.steps s) w) else Sum.inl ()) at hw
    by_cases ht : w∈t.parents <;> by_cases hu : w∈u.parents <;> simp [ht,hu] at hw ⊢
  have pos (w) (hw : w∈t.parents) : position 0 (c.steps s) w=position 0 (b.steps s) w := by
    simpa [EndpointCode.record,c,b,hw,(mem w).mp hw] using fields w
  have tEq : t=u := PlaneCutPrefix.ext_fields (Finset.ext mem) hs fun w hw ↦ by
    have iff (k) : k<t.degree w ↔ k<u.degree w := by rw [plane_child_slots t hw,plane_child_slots u ((mem w).mp hw),hs,mem]
    exact le_antisymm (Nat.le_of_not_gt (fun hh ↦ (lt_irrefl _) ((iff _).mp hh))) (Nat.le_of_not_gt (fun hh ↦ (lt_irrefl _) ((iff _).mpr hh)))
  subst u
  apply congrArg (Sigma.mk t); funext i
  have hn := (mem_erase.mp i.property).1
  have hv := (mem_erase.mp i.property).2
  let w := i.val.dropLast
  let k := i.val.getLast hn
  have ht : w++[k]=i.val := List.dropLast_append_getLast hn
  have hw : w∈t.parents := (t.rootSide _).mpr ⟨Descriptive.Tree.mem_of_append (ht.symm ▸ ((t.rootSide _).mp hv).1),
    fun hp ↦ ((t.rootSide _).mp hv).2 (hp.trans ⟨_,ht⟩)⟩
  have hh := pos i.val hv
  rw [← ht,position_child,position_child,pos _ hw,add_right_inj,ht] at hh
  have he : c.steps s i.val=b.steps s i.val := directionVector_injective hh
  simpa only [EndpointCode.steps,dite_eq_left i.property,c,b] using he

/-- A nonnegative function of the countable fully addressed endpoint codes induces a measurable test of the original record. -/
def codeTest (s : Dir d) (U : EndpointCode d → ℝ≥0∞) (R : SpineRecord d) : ℝ≥0∞ :=
  ∑' c, ({c.record s} : Set _).indicator (fun _ ↦ U c) R

omit [NeZero d] in
/-- The code test uses the cylinder sigma algebra of the actual spatial record. -/
theorem measurable_codeTest (s : Dir d) (U : EndpointCode d → ℝ≥0∞) : Measurable (codeTest s U) :=
  Measurable.tsum fun c ↦ measurable_const.indicator (measurableSet_spineRecord_singleton (c.record s))

omit [NeZero d] in
/-- Evaluating the induced test at a genuine endpoint recovers its prescribed code value exactly once. -/
theorem codeTest_record (s : Dir d) (U : EndpointCode d → ℝ≥0∞) (c : EndpointCode d) :
    codeTest s U (c.record s)=U c := by
  unfold codeTest; rw [tsum_eq_single c]
  · simp
  · intro b hb
    exact Set.indicator_of_notMem (fun h ↦ hb (endpointCode_record_injective s (Set.mem_singleton_iff.mp h).symm)) _

end BRW.Simplified.Dimer
