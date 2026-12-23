module

public import BRW.SimplifiedDimerForestOccurrences

@[expose] public section

/-! Sorted names for a complete finite labelled ordinary forest. Each term
in the count reads the name at its own actual colony entrance address.
Products are with respect to Lebesgue measure on the named simplex. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Name addresses in the two independent ordinary components, allocated separately even when both components visit the same site. -/
def forestNameKey (hd : 2≤d) (s t : BranchShape d) (a : s.Assignment hd × t.Assignment hd) : s.Nodes ⊕ t.Nodes → List ℕ
  | .inl i => 0::s.nodeKey hd a.1 i
  | .inr j => 1::t.nodeKey hd a.2 j

/-- Two different prescribed colonies in a configured two-tree forest always receive different independent name coordinates. -/
theorem forestNameKey_injective (hd : 2≤d) (s t : BranchShape d) (a : s.Assignment hd × t.Assignment hd) :
    Function.Injective (forestNameKey hd s t a) := by
  intro u v
  cases u with
  | inl u =>
    cases v with
    | inl v => intro h; exact congrArg Sum.inl (s.nodeKey_injective hd a.1 (List.cons.inj h).2)
    | inr v => simp [forestNameKey]
  | inr u =>
    cases v with
    | inl v => simp [forestNameKey]
    | inr v => intro h; exact congrArg Sum.inr (t.nodeKey_injective hd a.2 (List.cons.inj h).2)

/-- Sort a particular assignment by reading the names of its true entrance particles in the prescribed colony order. -/
def orderedOccurrence (p : CriticalOffspring) (hd : 2≤d) (s t : BranchShape d) {n : ℕ}
    (order : Fin n ≃ (s.Nodes ⊕ t.Nodes)) (B : Set (Fin n → Name)) (a : s.Assignment hd × t.Assignment hd)
    (Y : (Ord.Sample d × Ord.Sample d) × (List ℕ → Name)) : ℝ≥0∞ :=
  let v := fun i ↦ Y.2 (forestNameKey hd s t a (order i))
  if v∈B ∧ StrictMono v then s.occurrence p hd a.1 Y.1.1 * t.occurrence p hd a.2 Y.1.2 else 0

/-- Each occurrence can be recognized jointly in the two original trees and the list of independent names. -/
theorem measurable_orderedOccurrence (p : CriticalOffspring) (hd : 2≤d) (s t : BranchShape d) {n : ℕ}
    (order : Fin n ≃ (s.Nodes ⊕ t.Nodes)) {B : Set (Fin n → Name)} (hB : MeasurableSet B)
    (a : s.Assignment hd × t.Assignment hd) : Measurable (orderedOccurrence p hd s t order B a) := by
  have hm : MeasurableSet {v : Fin n → Name | StrictMono v} := by
    change MeasurableSet {v : Fin n → Name | ∀ i j : Fin n, i<j → v i<v j}
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hread : Measurable (fun Y : (Ord.Sample d × Ord.Sample d) × (List ℕ → Name) ↦ fun i ↦ Y.2 (forestNameKey hd s t a (order i))) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd
  exact Measurable.ite (hread (hB.inter hm)) (((s.measurable_occurrence p hd a.1).comp (measurable_fst.comp measurable_fst)).mul
    ((t.measurable_occurrence p hd a.2).comp (measurable_snd.comp measurable_fst))) measurable_const

/-- On the genuine two-ordinary-tree law, the density of the ordered labelled shape and its marks is the product of its local factors with respect to Lebesgue measure on the named simplex. -/
theorem named_forest_density (p : CriticalOffspring) (hd : 2≤d) (s t : BranchShape d) {n : ℕ}
    (order : Fin n ≃ (s.Nodes ⊕ t.Nodes)) {B : Set (Fin n → Name)} (hB : MeasurableSet B) :
    (∫⁻ Y, ∑' a, orderedOccurrence p hd s t order B a Y ∂((Ord.law p d).prod (Ord.law p d)).prod (nameLaw (List ℕ))) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v}) * (s.mass p hd * t.mass p hd) := by
  let C := Measure.pi (fun _ : Fin n ↦ (volume : Measure Name)) (B ∩ {v | StrictMono v})
  have hm a := measurable_orderedOccurrence p hd s t order hB a
  have hscore : Measurable (fun Y : Ord.Sample d × Ord.Sample d ↦ s.score p hd Y.1 * t.score p hd Y.2) :=
    ((s.measurable_score p hd).comp measurable_fst).mul ((t.measurable_score p hd).comp measurable_snd)
  rw [lintegral_prod _ (Measurable.tsum hm).aemeasurable,← ordinary_forest_product p hd s t,← lintegral_const_mul _ hscore]
  apply lintegral_congr; intro Y
  have hY (a : s.Assignment hd × t.Assignment hd) : Measurable (fun f : List ℕ → Name ↦ orderedOccurrence p hd s t order B a (Y,f)) :=
    (hm a).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_tsum fun a ↦ (hY a).aemeasurable]
  have term (a : s.Assignment hd × t.Assignment hd) :
      (∫⁻ f, orderedOccurrence p hd s t order B a (Y,f) ∂nameLaw (List ℕ)) =
        C * (s.occurrence p hd a.1 Y.1 * t.occurrence p hd a.2 Y.2) := by
    let key := forestNameKey hd s t a ∘ order
    let E := {f : List ℕ → Name | (fun i ↦ f (key i))∈B ∧ StrictMono (fun i ↦ f (key i))}
    have he : MeasurableSet E := by
      have r : Measurable (fun (f : List ℕ → Name) (i : Fin n) ↦ f (key i)) := Measurable.of_eval fun i ↦ measurable_pi_apply (key i)
      apply (r hB).inter
      change MeasurableSet {f : List ℕ → Name | ∀ i j : Fin n, i<j → f (key i)<f (key j)}
      simp only [Set.ofPred_forall]; exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    have eval (f : List ℕ → Name) : orderedOccurrence p hd s t order B a (Y,f) =
        E.indicator (fun _ ↦ s.occurrence p hd a.1 Y.1*t.occurrence p hd a.2 Y.2) f := by
      by_cases hf : f∈E
      · rw [Set.indicator_of_mem hf]; exact ite_eq_left hf
      · rw [Set.indicator_of_notMem hf]; exact ite_eq_right hf
    simp_rw [eval]
    rw [lintegral_indicator he,lintegral_const,Measure.restrict_apply_univ]
    exact (mul_comm ..).trans (congrArg (· * _) (named_simplex_mass key ((forestNameKey_injective hd s t a).comp order.injective) hB))
  simp_rw [term]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,s.sum_occurrence,t.sum_occurrence]
  rfl

end BRW.Simplified.Dimer
