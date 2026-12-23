module

public import BRW.SimplifiedDimerOrdinarySlot

@[expose] public section

/-! The hidden formal exit under the actual endpoint measure is a pointed
ordinary child with a prescribed direction and completely unread continuation.
The formula permits tests of the whole retained ordered spatial genealogy. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Cutting an independent ordinary input at a fixed child is a measurable addressed spatial record. -/
theorem measurable_ordinarySlot (v : List ℕ) : Measurable (fun X : Ord.Sample d ↦ ordinarySlot X v) := by
  apply measurable_comap_iff.mpr
  change Measurable (fun X : Ord.Sample d ↦ (Encodable.encode v,(ordinarySlot X v).particles))
  refine measurable_const.prodMk (Measurable.of_eval fun w ↦ ?_)
  exact Measurable.ite ((measurable_fst (measurableSet_mem_ordinaryTree w)).inter (MeasurableSet.const _))
    (measurable_inr.comp ((measurable_position 0 w).comp measurable_snd)) measurable_const

/-- The actual complete endpoint law is 2d times the sum over ordinary particles with prescribed formal exit, without a sterility restriction or a multiplicity factor. -/
theorem pointed_ordinary_endpoint (p : CriticalOffspring) (z : Site d) (s : Dir d) (F : SpineRecord d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ R, F R ∂endpointMeasure p z) = 2*(d:ℝ≥0∞) * ∫⁻ X : Ord.Sample d,
      ∑' w : List ℕ, if 2≤w.length ∧ w∈ordinaryTree X.1 ∧ X.2 w=s ∧ position 0 X.2 w.dropLast=z
        then F (ordinarySlot X w) else 0 ∂Ord.law p d := by
  rw [endpoint_formal_exit_integral p z s F hF]
  apply congrArg (2*(d:ℝ≥0∞)*·); apply lintegral_congr_ae
  have hf : ∀ᵐ X ∂Ord.law p d, (ordinaryTree X.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  filter_upwards [hf] with X hX
  let O (c : EndpointCode d) := formalExitCylinder c.1 (c.steps s)
  let V (c : EndpointCode d) := (O c).indicator (fun _ ↦
    if 2≤c.1.exitWord.length ∧ position 0 (c.steps s) c.1.exitWord.dropLast=z then F (c.record s) else 0) X
  have row (c : EndpointCode d) : V c=∑' w : List ℕ, if c.1.exitWord=w then V c else 0 := by
    rw [tsum_eq_single c.1.exitWord]; simp
    intro w hw; simp [Ne.symm hw]
  change (∑' c, V c)=_
  conv_lhs => arg 1; intro c; rw [row c]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro w
  by_cases hp : 2≤w.length ∧ w∈ordinaryTree X.1 ∧ X.2 w=s ∧ position 0 X.2 w.dropLast=z
  · have hn : w≠[] := by rintro rfl; simp at hp
    obtain ⟨c,⟨he,hc⟩,hu⟩ := ordinary_slot_code X s hX w hn hp.2.1 hp.2.2.1
    rw [ite_eq_left hp,tsum_eq_single c]
    · have ht := c.ordinary_actual s hc
      have hz : position 0 (c.steps s) c.1.exitWord.dropLast=z := ht.2.2.2.symm.trans (he ▸ hp.2.2.2)
      rw [ite_eq_left he]; dsimp only [V]
      rw [Set.indicator_of_mem (show X∈O c from hc),ite_eq_left ⟨he ▸ hp.1,hz⟩,← ht.2.2.1,he]
    · intro b hb
      by_cases h : b.1.exitWord=w
      · have hn : X∉O b := fun h' ↦ hb (hu _ ⟨h,h'⟩)
        simp [V,h,hn]
      · simp [h]
  · rw [ite_eq_right hp,ENNReal.tsum_eq_zero]
    intro c
    by_cases hh : c.1.exitWord=w
    · rw [ite_eq_left hh]
      by_cases hc : X∈O c
      · have ht := c.ordinary_actual s hc
        exact (Set.indicator_of_mem hc _).trans (ite_eq_right (fun ⟨hl,hz⟩ ↦
          hp (hh ▸ ⟨hl,ht.1,ht.2.1,ht.2.2.2.trans hz⟩)))
      · exact Set.indicator_of_notMem hc _
    · exact ite_eq_right hh

end BRW.Simplified.Dimer
