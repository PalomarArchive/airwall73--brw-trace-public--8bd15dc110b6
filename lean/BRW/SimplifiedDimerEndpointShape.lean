module

public import BRW.SimplifiedDimerEndpointDecode
public import BRW.SimplifiedDimerBranchCylinders

@[expose] public section

/-! A complete prescribed marked shape can be counted directly on the
original endpoint record. All its real particles are retained. Its unique
formal slot reads the prescribed step and integrates out the continuation. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A representative of a full endpoint cylinder with exactly the recorded real fields. -/
def EndpointCode.sample (c : EndpointCode d) (δ : Dir d) : Ord.Sample d := (c.1.degree,c.steps δ)

omit [NeZero d] in
/-- The canonical filling realizes its own formal-exit cylinder. -/
theorem EndpointCode.sample_mem (c : EndpointCode d) (δ : Dir d) :
    c.sample δ∈formalExitCylinder c.1 (c.steps δ) := ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

/-- On a full formal-exit cylinder the marked occurrence of a complete assignment is independent of the filling at and beyond the single vacant child. -/
theorem BranchShape.occurrence_cylinder (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d)
    (a : S.Assignment hd) (v : S.Gaps) (hu : ∀ i, i=v) (c : EndpointCode d) (δ : Dir d)
    (hv : S.gapKey hd a v=c.1.exitWord) {X Y : Ord.Sample d}
    (hx : X∈formalExitCylinder c.1 (c.steps δ)) (hy : Y∈formalExitCylinder c.1 (c.steps δ)) :
    S.occurrence p hd a X=S.occurrence p hd a Y := by
  have rel {A B : Ord.Sample d} (hA : A∈formalExitCylinder c.1 (c.steps δ)) (hB : B∈formalExitCylinder c.1 (c.steps δ))
      (ha : A∈S.realEvent hd a) : B∈S.realEvent hd a := by
    have mem (w) (hw : w∈S.realWords hd a) : w∈c.1.parents := by
      apply ((formal_plane_real c.1 A.1 hA.1).2 w).mpr
      simpa only [← hv] using (S.one_slot_domain hd a v hu ha w).mp hw
    apply S.realEvent_congr hd a ha
    · exact fun w hw ↦ (hB.1 w (mem w hw)).trans (hA.1 w (mem w hw)).symm
    · intro w hn hw
      have hs : w∈insert c.1.exitWord (c.1.parents.erase []) := by
        rcases hw with hw | ⟨i,rfl⟩
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hn,mem w hw⟩)
        · rw [hu i,hv]; exact mem_insert_self ..
      exact (hB.2 w hs).trans (hA.2 w hs).symm
  rw [S.occurrence_eq_indicator,S.occurrence_eq_indicator]
  by_cases h : X∈S.realEvent hd a
  · simp [h,rel hx hy h]
  · have hn : Y∉S.realEvent hd a := fun e ↦ h (rel hy hx e)
    simp [h,hn]

/-- Count the specified marked assignment on the actual endpoint, using its distinguished slot and recording all real attachments. -/
def BranchShape.endpointOccurrence (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d)
    (a : S.Assignment hd) (v : S.Gaps) (δ : Dir d) : SpineRecord d → ℝ≥0∞ :=
  codeTest δ fun c ↦ if S.gapKey hd a v=c.1.exitWord then S.occurrence p hd a (c.sample δ) else 0

/-- This prescribed full marked assignment defines a measurable test on the original endpoint record. -/
theorem BranchShape.measurable_endpointOccurrence (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d)
    (a : S.Assignment hd) (v : S.Gaps) (δ : Dir d) : Measurable (S.endpointOccurrence p hd a v δ) := measurable_codeTest ..

/-- Exact single-assignment density under the actual endpoint law. Its addressed hidden slot must leave the specified site in the prescribed direction. -/
theorem BranchShape.endpointOccurrence_integral (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d)
    (a : S.Assignment hd) (v : S.Gaps) (hu : ∀ i, i=v) (δ : Dir d) (z : Site d) :
    (∫⁻ R, S.endpointOccurrence p hd a v δ R ∂endpointMeasure p z) =
    2*(d:ℝ≥0∞) * ∫⁻ X : Ord.Sample d, let w := S.gapKey hd a v
      if 2≤w.length ∧ w∈ordinaryTree X.1 ∧ X.2 w=δ ∧ position 0 X.2 w.dropLast=z then S.occurrence p hd a X else 0 ∂Ord.law p d := by
  rw [pointed_ordinary_endpoint p z δ _ (S.measurable_endpointOccurrence ..)]
  apply congrArg (2*(d:ℝ≥0∞)*·)
  have hf : ∀ᵐ X ∂Ord.law p d, (ordinaryTree X.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  apply lintegral_congr_ae; filter_upwards [hf] with X hX
  let k := S.gapKey hd a v
  let good (w : List ℕ) := 2≤w.length ∧ w∈ordinaryTree X.1 ∧ X.2 w=δ ∧ position 0 X.2 w.dropLast=z
  have read (w) (hw : good w) : S.endpointOccurrence p hd a v δ (ordinarySlot X w)=if k=w then S.occurrence p hd a X else 0 := by
    have hn : w≠[] := by intro e; have := hw.1; simp [e] at this
    obtain ⟨c,⟨hc,hform⟩,_⟩ := ordinary_slot_code X δ hX w hn hw.2.1 hw.2.2.1
    rw [← hc,(c.ordinary_actual δ hform).2.2.1,BranchShape.endpointOccurrence,codeTest_record]
    split_ifs with he
    · exact S.occurrence_cylinder p hd a v hu c δ he (c.sample_mem δ) hform
    · rfl
  change (∑' w, if good w then S.endpointOccurrence p hd a v δ (ordinarySlot X w) else 0)=if good k then S.occurrence p hd a X else 0
  rw [tsum_eq_single k]
  · by_cases h : good k <;> simp [h,read k]
  · intro w hw
    by_cases hg : good w
    · rw [ite_eq_left hg,read w hg,ite_eq_right (Ne.symm hw)]
    · exact ite_eq_right hg

end BRW.Simplified.Dimer
