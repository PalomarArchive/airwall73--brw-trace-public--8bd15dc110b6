module

public import BRW.FreshDegree
public import BRW.SpineMoment

@[expose] public section

/-! A generation of the Kesten tree has mean size (1+nσ²). Each ordinary
particle replaces itself in expectation, while the unique spine particle
starts on average σ² new ordinary lineages. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BRW

abbrev Generation (n : ℕ) := {w : List ℕ // w.length = n}

private def appendChild {n : ℕ} (q : Generation n × ℕ) : Generation (n+1) :=
  ⟨q.1.val ++ [q.2], by simp [q.1.property]⟩

private def generationChildren (n : ℕ) : Generation n × ℕ ≃ Generation (n+1) :=
  Equiv.ofBijective appendChild (by
    constructor
    · rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨u, hu⟩, k⟩ h
      have h' : w ++ [j] = u ++ [k] := congrArg Subtype.val h
      obtain ⟨rfl, rfl⟩ : w = u ∧ j = k := by simpa using h'
      rfl
    · rintro ⟨w, hw⟩
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton v j _ =>
        exact ⟨(⟨v, by simpa using hw⟩, j), rfl⟩)

private theorem sum_at_spine {n : ℕ} (ω : KestenSample) (a : ℝ≥0∞) :
    (∑' w : Generation n, if w.val = spine ω n then a else 0) = a := by
  classical
  let s : Generation n := ⟨spine ω n, length_spine ω n⟩
  have he (w : Generation n) : w.val = spine ω n ↔ w = s :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  simp_rw [he]
  simp

private theorem sum_range_indicator (k : ℕ) :
    (∑' j : ℕ, if j < k then (1 : ℝ≥0∞) else 0) = k := by
  classical
  rw [tsum_eq_sum (s := Finset.range k) (fun j hj ↦ by simp_all)]
  simp only [Finset.sum_congr rfl (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)), Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_range]

private theorem sum_except_mark (m : MarkedFamily) :
    (∑' j : ℕ, if j < m.1 ∧ j ≠ m.2.val then (1 : ℝ≥0∞) else 0) = ((m.1 - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let s := (Finset.range m.1).erase m.2.val
  have hs (j : ℕ) : j ∈ s ↔ j < m.1 ∧ j ≠ m.2.val := by simp [s, and_comm]
  rw [tsum_eq_sum (s := s) (fun j hj ↦ by simp_all)]
  simp only [← hs, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp [s, Finset.card_erase_of_mem (Finset.mem_range.mpr m.2.isLt)]

private def offCount (n : ℕ) (ω : KestenSample) : ℝ≥0∞ := by
  classical
  exact ∑' w : Generation n, (offSpineEvent w.val).indicator (1 : KestenSample → ℝ≥0∞) ω

private theorem offCount_succ (n : ℕ) (ω : KestenSample) :
    offCount (n+1) ω =
      (∑' w : Generation n, (offSpineEvent w.val).indicator (fun a : KestenSample ↦ (a.2 w.val : ℝ≥0∞)) ω)
        + (((ω.1 n).1 - 1 : ℕ) : ℝ≥0∞) := by
  classical
  unfold offCount
  rw [← (generationChildren n).tsum_eq, ENNReal.tsum_prod']
  rw [← sum_at_spine ω (n := n) (((ω.1 n).1 - 1 : ℕ) : ℝ≥0∞), ← ENNReal.tsum_add]
  apply tsum_congr
  rintro ⟨w, hw⟩
  change (∑' j : ℕ, (offSpineEvent (w ++ [j])).indicator (1 : KestenSample → ℝ≥0∞) ω) = _
  have child (j : ℕ) : w ++ [j] ∈ kestenTree ω ↔ w ∈ kestenTree ω ∧ j < kestenDegree ω w :=
    child_mem_ordinaryTree _ _ _
  have mark (j : ℕ) : w ++ [j] = spine ω (n+1) ↔ w = spine ω n ∧ j = (ω.1 n).2.val := by
    simp [spine]
  by_cases he : w = spine ω n
  · have ht : w ∈ kestenTree ω := he ▸ spine_mem_kestenTree ω n
    have hk : kestenDegree ω w = (ω.1 n).1 := by simp [kestenDegree, he]
    simp only [Set.indicator_apply, offSpineEvent, Set.mem_ofPred_eq, Pi.one_apply,
      List.length_append, List.length_singleton, hw, child, ht, true_and, hk]
    simp only [he, ne_eq, not_true_eq_false, ite_false, ite_true, zero_add]
    simpa [spine] using sum_except_mark (ω.1 n)
  · by_cases ht : w ∈ kestenTree ω
    · simpa [Set.indicator_apply, offSpineEvent, child, hw, mark, he, ht, kestenDegree,
        List.length_append] using sum_range_indicator (ω.2 w)
    · simp [offSpineEvent, child, hw, mark, he, ht, List.length_append]

private theorem measurable_offCount (n : ℕ) : Measurable (offCount n) :=
  Measurable.tsum fun w ↦ measurable_one.indicator (measurableSet_offSpineEvent w.val)

private theorem mean_offCount (p : CriticalOffspring) (n : ℕ) :
    (∫⁻ ω, offCount n ω ∂kestenLaw p) = (n : ℝ≥0∞) * p.variance := by
  classical
  induction n with
  | zero =>
    have hzero (ω : KestenSample) : offCount 0 ω = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      rintro ⟨w, hw⟩
      have : w = [] := List.length_eq_zero_iff.mp hw
      simp [this, offSpineEvent, spine]
    simp [hzero]
  | succ n ih =>
    have hm (w : Generation n) : Measurable ((offSpineEvent w.val).indicator
        (fun a : KestenSample ↦ (a.2 w.val : ℝ≥0∞))) :=
      ((measurable_of_countable _).comp ((measurable_pi_apply w.val).comp measurable_snd)).indicator
        (measurableSet_offSpineEvent w.val)
    simp_rw [offCount_succ]
    rw [lintegral_add_left (Measurable.tsum hm), lintegral_tsum (fun w ↦ (hm w).aemeasurable),
      p.mean_extraChildren_at]
    simp_rw [offSpineDegree_mean]
    have hold : (∫⁻ ω, offCount n ω ∂kestenLaw p) =
        ∑' w : Generation n, kestenLaw p (offSpineEvent w.val) := by
      unfold offCount
      rw [lintegral_tsum (fun w : Generation n ↦
        (measurable_one.indicator (measurableSet_offSpineEvent w.val)).aemeasurable)]
      simp_rw [lintegral_indicator_one (measurableSet_offSpineEvent _)]
    rw [← hold, ih, Nat.cast_succ, add_mul, one_mul]

/-- Mean population of generation n, before the spatial steps are sampled. -/
theorem generationMean (p : CriticalOffspring) (n : ℕ) :
    (∑' w : Generation n, kestenLaw p {ω | w.val ∈ kestenTree ω}) =
      1 + (n : ℝ≥0∞) * p.variance := by
  classical
  have hsplit (w : Generation n) (ω : KestenSample) :
      ({a : KestenSample | w.val ∈ kestenTree a}).indicator (1 : KestenSample → ℝ≥0∞) ω =
        (if w.val = spine ω n then 1 else 0) +
          (offSpineEvent w.val).indicator (1 : KestenSample → ℝ≥0∞) ω := by
    by_cases he : w.val = spine ω n
    · simp [offSpineEvent, he, spine_mem_kestenTree]
    · by_cases ht : w.val ∈ kestenTree ω <;>
        simp [offSpineEvent, w.property, ht, he]
  have hsum (ω : KestenSample) :
      (∑' w : Generation n, ({a : KestenSample | w.val ∈ kestenTree a}).indicator
        (1 : KestenSample → ℝ≥0∞) ω) = 1 + offCount n ω := by
    simp_rw [hsplit]
    rw [ENNReal.tsum_add, sum_at_spine]
    rfl
  simp_rw [← lintegral_indicator_one (measurableSet_mem_kestenTree _)]
  rw [← lintegral_tsum (fun w : Generation n ↦
    (measurable_one.indicator (measurableSet_mem_kestenTree w.val)).aemeasurable)]
  simp_rw [hsum]
  rw [lintegral_add_left measurable_const, mean_offCount]
  simp

end BRW
