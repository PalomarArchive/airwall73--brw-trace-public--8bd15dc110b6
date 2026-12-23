module

public import BRW.MergedSchedulePaths
public import LatticeProb.Walk.Infinite

@[expose] public section

/-! The same conditional probabilities on the infinite path space of the walk. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical

namespace BRW.Merged.Heat
variable {d n : ℕ} [NeZero d] {m : Fin d → ℕ}

def cylinders (B : Finset (Histories n m)) : Set (ℕ → Dir d) :=
  take d n ⁻¹' (↑(B.image Subtype.val) : Set (Fin n → Dir d))

theorem cylinder_mass (B : Finset (Histories n m)) :
    (pathLaw d).real (cylinders B) = (B.card : ℝ) * (((2 * d) ^ n : ℕ) : ℝ)⁻¹ := by
  have hm := (B.image Subtype.val).measurableSet
  rw [cylinders, measureReal_def, ← Measure.map_apply (measurable_take d n) hm,
    pathLaw_map_take, ← measureReal_def, ← sum_measureReal_singleton]
  simp only [measureReal_def, LatticeProb.walkLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    walkPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, sum_const, nsmul_eq_mul,
    card_image_of_injective _ Subtype.val_injective]

omit [NeZero d] in
theorem count_event (n : ℕ) (m : Fin d → ℕ) :
    cylinders (univ : Finset (Histories n m)) =
      {ω : ℕ → Dir d | cnt (fun j : Fin n ↦ (ω j).1) = m} := by
  ext ω
  simp only [cylinders, Set.mem_preimage, mem_coe, mem_image, mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw⟩
    change cnt (fun j ↦ (take d n ω j).1) = m
    rw [← hw]
    exact w.property
  · exact fun h ↦ ⟨⟨take d n ω, h⟩, rfl⟩

theorem given_counts (n : ℕ) (m : Fin d → ℕ) (h : Nonempty (Schedules n m))
    (A : ∀ i, Finset (Fin (m i) → Bool)) :
    let D := (pathLaw d).real {ω | cnt (fun j : Fin n ↦ (ω j).1) = m}
    0 < D ∧ (pathLaw d).real (cylinders
        (univ.filter fun w : Histories n m ↦ ∀ i, (separate n m w).2 i ∈ A i)) / D =
      ∏ i, ((A i).card : ℝ) / 2 ^ m i := by
  dsimp only
  have hpos : 0 < Fintype.card (Histories n m) := Fintype.card_pos_iff.mpr
    ⟨(separate n m).symm (h.some, fun _ _ ↦ true)⟩
  have hd : 0 < d := NeZero.pos d
  rw [← count_event, cylinder_mass, cylinder_mass, card_univ, mul_div_mul_right _ _ (by positivity)]
  exact ⟨by positivity, conditional_paths n m h A⟩

end BRW.Merged.Heat
