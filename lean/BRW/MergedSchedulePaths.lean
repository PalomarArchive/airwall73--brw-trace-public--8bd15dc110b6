module

public import BRW.MergedScheduleProduct

@[expose] public section

/-! Section 3.1. Coordinate walks at their own step times given only the counts.
All direction words of length n have the same mass. -/

noncomputable section

open Finset LatticeProb
open scoped Classical

namespace BRW.Merged.Heat

variable {d n : ℕ} {m : Fin d → ℕ}

abbrev Schedules (n : ℕ) (m : Fin d → ℕ) :=
  {c : Fin n → Fin d // cnt c = m}

abbrev Histories (n : ℕ) (m : Fin d → ℕ) :=
  {w : Fin n → Dir d // cnt (fun j ↦ (w j).1) = m}

def slots (c : Schedules n m) (i : Fin d) : Finset (Fin n) :=
  univ.filter (fun t ↦ c.val t = i)

theorem slots_card (c : Schedules n m) (i : Fin d) : (slots c i).card = m i := by
  rw [← congrFun c.property i, cnt, slots, sum_boole, Nat.cast_id]

/-- The time of the k-th step in direction i, in chronological order. -/
def time (c : Schedules n m) (i : Fin d) : Fin (m i) ≃o slots c i :=
  (slots c i).orderIsoOfFin (slots_card c i)

def times (c : Schedules n m) : (Σ i, Fin (m i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i ↦ (time c i).toEquiv.trans
    (Equiv.subtypeEquivRight (p := fun j ↦ j ∈ slots c i)
      (q := fun j ↦ c.val j = i) (fun j ↦ by simp [slots]))).trans
    (Equiv.sigmaFiberEquiv c.val)

def paths (c : Schedules n m) : (Fin n → Bool) ≃ (∀ i, Fin (m i) → Bool) :=
  ((times c).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (β := fun i ↦ Fin (m i)) fun _ _ ↦ Bool)

theorem paths_apply (c : Schedules n m) (u : Fin n → Bool) (i : Fin d) (k : Fin (m i)) :
    paths c u i k = u (time c i k).val := rfl

def separate (n : ℕ) (m : Fin d → ℕ) :
    Histories n m ≃ Schedules n m × (∀ i, Fin (m i) → Bool) where
  toFun w :=
    let c : Schedules n m := ⟨fun j ↦ (w.val j).1, w.property⟩
    (c, paths c (fun j ↦ (w.val j).2))
  invFun a := ⟨fun j ↦ (a.1.val j, (paths a.1).symm a.2 j), a.1.property⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    dsimp only
    rw [Equiv.apply_symm_apply]

theorem coordinate_position (w : Histories n m) (i : Fin d) (t : ℕ) :
    pos w.val t i =
      ∑ k : Fin (m i),
        if ((time (separate n m w).1 i k).val : ℕ) < t then
          (if (separate n m w).2 i k then 1 else -1) else 0 := by
  let c := (separate n m w).1
  let f := fun j : Fin n ↦ if (j : ℕ) < t then (if (w.val j).2 then (1 : ℤ) else -1) else 0
  calc
    _ = ∑ j ∈ slots c i, f j := by
      rw [pos, Finset.sum_apply, slots, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : (w.val j).1 = i
      · by_cases h' : (j : ℕ) < t <;> simp [f, c, separate, dirVec, h, h']
      · by_cases h' : (j : ℕ) < t <;> simp [c, separate, dirVec, h, Ne.symm h, h']
    _ = ∑ k : Fin (m i), f (time c i k).val := by
      rw [← Finset.sum_attach]
      exact ((time c i).toEquiv.sum_comp fun j ↦ f j.val).symm
    _ = _ := rfl

/-- Conditional probabilities of any events of the individual sign paths.
The counts can be zero. Only the whole count vector has to be attainable. -/
theorem conditional_paths (n : ℕ) (m : Fin d → ℕ) (h : Nonempty (Schedules n m))
    (A : ∀ i, Finset (Fin (m i) → Bool)) :
    ((univ.filter fun w : Histories n m ↦ ∀ i, (separate n m w).2 i ∈ A i).card : ℝ) /
      Fintype.card (Histories n m) = ∏ i, ((A i).card : ℝ) / 2 ^ m i := by
  have hc : (univ.filter fun w : Histories n m ↦ ∀ i, (separate n m w).2 i ∈ A i).card =
      ((univ : Finset (Schedules n m)) ×ˢ Fintype.piFinset A).card := by
    exact Finset.card_equiv (separate n m) (by simp)
  rw [hc, Fintype.card_congr (separate n m), card_product, card_univ,
    Fintype.card_piFinset, Fintype.card_prod, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, prod_div_distrib]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Fintype.card_pos_iff.mpr h).ne')

end BRW.Merged.Heat
