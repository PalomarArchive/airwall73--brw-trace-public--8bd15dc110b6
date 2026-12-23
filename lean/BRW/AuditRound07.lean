module

public import BRW.EternalInverse

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Cut
open scoped ENNReal BigOperators

-- Fix the public types separately from the numerical checks.
example (p : CriticalOffspring) (r : ℕ) (hr : 0 < r) :
    ((r^2 : ℕ) : ℝ≥0∞) * inverseMass p r =
      ∑' z : Site 5, ∫⁻ ω,
        invVisits r (eternalTree z ω) * blockVisits r (r^2) z ω ∂spatialLaw p 5 :=
  count_ancestors p r hr

example (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
      (∑' z : Site 5, Ord.law p 5 (blockHit r z)) ≤ ENNReal.ofReal (C * (r : ℝ)^3) :=
  blockHit_sum_le p

example (p : CriticalOffspring) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ,
      inverseMass p r ≤ ENNReal.ofReal B * (1 + (r : ℝ≥0∞)) :=
  reciprocal_visits_bound p

#print axioms BRW.Cut.count_ancestors
#print axioms BRW.Cut.blockHit_sum_le
#print axioms BRW.Cut.reciprocal_visits_bound
#print axioms BRW.Cut.measurableSet_blockHit
#print axioms BRW.Cut.blockVisits_le_visitCount

namespace Round07

noncomputable section
open scoped Classical

def Q (r : ℕ) : Finset (Site 5) := latticeCube 0 r

lemma card_Q (r : ℕ) : (Q r).card = (2*r+1)^5 := by
  simp [Q, latticeCube, Pi.card_Icc, Int.card_Icc]
  omega

-- (a) Truncate the denominator to the root and its parent. For fixed
-- direction a, exactly one face of starting sites loses the second visit.
def stay (r : ℕ) (a : Dir 5) := (Q r).filter fun x ↦ x + dirVec a ∈ Q r

lemma stay_card (r : ℕ) (a : Dir 5) : (stay r a).card = 2*r*(2*r+1)^4 := by
  let lo := fun j ↦ max (-(r : ℤ)) (-r - dirVec a j)
  let hi := fun j ↦ min (r : ℤ) (r - dirVec a j)
  have he : stay r a = Finset.Icc lo hi := by
    ext x
    simp only [stay, Q, latticeCube, Int.floor_natCast, Pi.zero_apply, zero_sub, zero_add,
      Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Pi.add_apply, lo, hi, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩, h₃,h₄⟩
      constructor <;> intro j <;> specialize h₁ j <;> specialize h₂ j <;>
        specialize h₃ j <;> specialize h₄ j <;> omega
    · rintro ⟨hl,hh⟩
      refine ⟨⟨fun j ↦ (hl j).1, fun j ↦ (hh j).1⟩, ?_, ?_⟩
      · intro j
        have := (hl j).2
        omega
      · intro j
        have := (hh j).2
        omega
  rw [he, Pi.card_Icc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
  have other (j : Fin 5) (hj : j ∈ Finset.univ.erase a.1) :
      (Finset.Icc (lo j) (hi j)).card = 2*r+1 := by
    simp [lo, hi, Int.card_Icc, dirVec, Finset.ne_of_mem_erase hj]
    omega
  have moved : (Finset.Icc (lo a.1) (hi a.1)).card = 2*r := by
    cases h : a.2 <;> simp [lo, hi, Int.card_Icc, dirVec, h] <;> omega
  rw [moved, Finset.prod_congr rfl other, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  rfl

lemma two_visits (r : ℕ) (x : Site 5) (ω : SpatialSample 5) (hx : x ∈ Q r)
    (hy : x + dirVec (ω.2 [1]) ∈ Q r) :
    2 ≤ visitCount r (eternalTree x ω) := by
  have h₀ : (0, []) ∈ (eternalTree x ω).vertices := (originVertex x ω).property
  have h₁ : (1, []) ∈ (eternalTree x ω).vertices := trivial
  have e₀ : (eternalTree x ω).site (0, []) = x := origin_site x ω
  have e₁ : (eternalTree x ω).site (1, []) = x + dirVec (ω.2 [1]) := by
    simp [eternalTree, ancestorSite]
  rw [visitCount_eq_tsum]
  refine le_trans ?_ (ENNReal.sum_le_tsum ({(0, []), (1, [])} : Finset Address))
  unfold Q at hx hy
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  norm_num [h₀, h₁, e₀, e₁, hx, hy]

lemma truncate_start (r : ℕ) (ω : SpatialSample 5) (x : Site 5) (hx : x ∈ Q r) :
    2 * invVisits r (eternalTree x ω) +
      (if x + dirVec (ω.2 [1]) ∈ Q r then 1 else 0) ≤ 2 := by
  have h := one_le_visitCount x r hx ω
  rw [invVisits, ite_eq_right (zero_lt_one.trans_le h).ne']
  split_ifs with hy
  · have hb := (mul_le_mul_left (two_visits r x ω hx hy) _).trans (ENNReal.mul_inv_le_one _)
    exact (add_le_add hb le_rfl).trans_eq (by norm_num)
  · rw [add_zero]
    exact (mul_le_mul_right (ENNReal.inv_le_one.mpr h) _).trans_eq (mul_one _)

lemma truncate_sample (r : ℕ) (ω : SpatialSample 5) :
    (∑ x ∈ Q r, invVisits r (eternalTree x ω)) ≤ ((r+1)*(2*r+1)^4 : ℕ) := by
  have h := Finset.sum_le_sum (truncate_start r ω)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    show ((Q r).filter fun x ↦ x + dirVec (ω.2 [1]) ∈ Q r).card = 2*r*(2*r+1)^4 from
      stay_card r _, card_Q] at h
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  apply ENNReal.le_of_add_le_add_right (ENNReal.natCast_ne_top (2*r*(2*r+1)^4))
  exact h.trans_eq (by push_cast; ring)

lemma truncate_mass (p : CriticalOffspring) (r : ℕ) :
    inverseMass p r ≤ ((r+1)*(2*r+1)^4 : ℕ) := by
  have hm (x : Site starDim) : Measurable (fun ω ↦ invVisits r (eternalTree x ω)) :=
    (measurable_invVisits r).comp (measurable_eternalTree x)
  rw [inverseMass, atStarts, ← lintegral_finsetSum _ (fun x _ ↦ hm x)]
  exact (lintegral_mono (μ := spatialLaw p 5)
    (g := fun _ ↦ (((r+1)*(2*r+1)^4 : ℕ) : ℝ≥0∞)) (truncate_sample r)).trans_eq (by simp)

theorem small_radii (p : CriticalOffspring) :
    inverseMass p 1 ≤ 162 ∧ inverseMass p 2 ≤ 1875 ∧ 4 * inverseMass p 2 ≤ 7500 := by
  have h₁ := truncate_mass p 1
  have h₂ := truncate_mass p 2
  norm_num at h₁ h₂
  exact ⟨h₁, h₂, (mul_le_mul_right h₂ 4).trans_eq (by norm_num)⟩

-- (b) The actual latticeCube, with equality even in the volume bound.
theorem outer_cube (r : ℕ) :
    (∑ _z ∈ Q (4*r), (1 : ℕ)) = (Q (4*r)).card ∧ (Q (4*r)).card ≤ (8*r+1)^5 := by
  simp [card_Q, ← mul_assoc]

theorem outer_values :
    (∑ _z ∈ Q (4*1), (1 : ℕ)) = 59049 ∧
    (∑ _z ∈ Q (4*2), (1 : ℕ)) = 1419857 := by
  norm_num [card_Q]

#check small_radii
#check outer_cube
#check outer_values
#print axioms small_radii
#print axioms outer_cube
#print axioms outer_values
end

-- Enumerate all ten directions and translated starts in {0,...,2r}^5.
-- Each pair contributes twice its truncated reciprocal, hence divisor 20.
def finiteCheck (r : ℕ) :=
  let n := r^2
  let raw := ∑ a : Dir 5, ∑ x : Fin 5 → Fin (2*r+1),
    if ∀ j, |((x j).val : ℤ) - r + dirVec a j| ≤ (r : ℤ) then (1 : ℕ) else 2
  (r, n, (Finset.Ico n (2*n)).sort (· ≤ ·), raw, raw / 20, n * (raw / 20))

-- Directly sum over five integer intervals, independently of card_Q.
def cubeCheck (r : ℕ) :=
  let I := Finset.Icc (-(4 * (r : ℤ))) (4 * (r : ℤ))
  let total := ∑ _a ∈ I, ∑ _b ∈ I, ∑ _c ∈ I, ∑ _d ∈ I, ∑ _e ∈ I, (1 : ℕ)
  (r, total, I.card^5, (8*r+1)^5)

#eval ("r, n, generations, raw, bound, n*bound", finiteCheck 1)
#eval ("r, n, generations, raw, bound, n*bound", finiteCheck 2)
#eval ("r, sum, card, upper", cubeCheck 1)
#eval ("r, sum, card, upper", cubeCheck 2)

end Round07
