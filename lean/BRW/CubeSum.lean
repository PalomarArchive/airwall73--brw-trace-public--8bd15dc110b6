module

public import BRW.OccupationStatement

@[expose] public section

/-! Uniform summation over a translated lattice cube in the maximum norm.
At each dyadic scale the near part lies in a smaller cube centered at the
source, and the far part is bounded by volume times the boundary weight. -/

noncomputable section

namespace BRW

open LatticeProb

variable {d : ℕ}

theorem mem_latticeCube_iff_dist_le (z v : Site d) {r : ℝ} (hr : 0 ≤ r) :
    v ∈ latticeCube z r ↔ dist z v ≤ r := by
  rw [latticeCube, Finset.mem_Icc, dist_pi_le_iff hr]
  simp only [Int.dist_eq', ← Int.le_floor, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    specialize h₁ i
    specialize h₂ i
    change z i - ⌊r⌋ ≤ v i at h₁
    change v i ≤ z i + ⌊r⌋ at h₂
    constructor <;> omega
  · intro h
    constructor
    · intro i
      change z i - ⌊r⌋ ≤ v i
      have := h i
      omega
    · intro i
      change v i ≤ z i + ⌊r⌋
      have := h i
      omega

theorem card_latticeCube_le (z : Site d) {r : ℝ} (hr : 0 ≤ r) :
    ((latticeCube z r).card : ℝ) ≤ (2 * r + 1) ^ d := by
  have hfloor := Int.floor_nonneg.mpr hr
  have h (i : Fin d) : ((z i + ⌊r⌋ + 1 - (z i - ⌊r⌋)).toNat : ℝ) =
      2 * (⌊r⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  simp only [latticeCube, Pi.card_Icc, Int.card_Icc, Nat.cast_prod, h, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  gcongr
  exact Int.floor_le r

private theorem cube_weight_nonneg (y v : Site d) : 0 ≤ (1 + dist y v) ^ (4 - (d : ℝ)) :=
  Real.rpow_nonneg (by positivity) _

private theorem cubeSum_dyadic (hd : 4 < d) (n : ℕ) (y z : Site d) :
    ∑ v ∈ latticeCube z ((2 : ℝ) ^ n), (1 + dist y v) ^ (4 - (d : ℝ)) ≤
      (5 : ℝ) ^ d * ((2 : ℝ) ^ n) ^ 4 := by
  have hneg : 4 - (d : ℝ) ≤ 0 := by exact_mod_cast (show (4 : ℤ) - d ≤ 0 by omega)
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, one_pow, mul_one]
    calc
      _ ≤ ∑ _v ∈ latticeCube z 1, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [dist_nonneg (x := y) (y := v)]) hneg
      _ = ((latticeCube z 1).card : ℝ) := by simp
      _ ≤ _ := (card_latticeCube_le z (r := 1) (by norm_num)).trans (by gcongr; norm_num)
  | succ n ih =>
    let a := (2 : ℝ) ^ n
    have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
    have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
    let s := latticeCube z (a * 2)
    let near (v : Site d) := dist y v ≤ a
    let f (v : Site d) := (1 + dist y v) ^ (4 - (d : ℝ))
    have hnear : s.filter near ⊆ latticeCube y a := fun v hv ↦
      (mem_latticeCube_iff_dist_le _ _ ha'.le).mpr (Finset.mem_filter.mp hv).2
    have hnearSum : ∑ v ∈ s.filter near, f v ≤ 5 ^ d * a ^ 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hnear (fun v _ _ ↦ cube_weight_nonneg _ _)).trans (ih y)
    have hfar (v : Site d) (hv : v ∈ s.filter (fun v ↦ ¬near v)) :
        f v ≤ a ^ (4 - (d : ℝ)) := by
      have hdist : ¬ dist y v ≤ a := (Finset.mem_filter.mp hv).2
      exact Real.rpow_le_rpow_of_nonpos ha' (by linarith) hneg
    have hcard : (s.card : ℝ) ≤ (5 * a) ^ d :=
      (card_latticeCube_le z (r := a * 2) (by positivity)).trans (by gcongr; linarith)
    have hfarSum : ∑ v ∈ s.filter (fun v ↦ ¬near v), f v ≤ 5 ^ d * a ^ 4 := calc
      _ ≤ ∑ _v ∈ s.filter (fun v ↦ ¬near v), a ^ (4 - (d : ℝ)) := Finset.sum_le_sum hfar
      _ = ((s.filter (fun v ↦ ¬near v)).card : ℝ) * a ^ (4 - (d : ℝ)) := by simp
      _ ≤ (5 * a) ^ d * a ^ (4 - (d : ℝ)) := by
        gcongr
        exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hcard
      _ = _ := by
        rw [mul_pow, Real.rpow_sub ha', Real.rpow_natCast, Real.rpow_ofNat]
        field_simp
    change ∑ v ∈ s, f v ≤ 5 ^ d * (a * 2) ^ 4
    rw [← Finset.sum_filter_add_sum_filter_not s near f, mul_pow]
    nlinarith [hnearSum, hfarSum, show 0 ≤ (5 : ℝ)^d * a^4 by positivity]

/-- Summing the pointwise decay bound from Lemma 2.1 costs at most a constant
times the fourth power of the radius, uniformly in both centers. -/
theorem exists_cubeSum_decay_le (d : ℕ) (hd : 4 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y z : Site d) (r : ℝ), 1 ≤ r →
      ∑ v ∈ latticeCube z r, (1 + dist y v) ^ (4 - (d : ℝ)) ≤ K * r ^ 4 := by
  refine ⟨16 * 5 ^ d, by positivity, ?_⟩
  intro y z r hr
  obtain ⟨n, hlow, hhigh⟩ := exists_nat_pow_near hr (show (1 : ℝ) < 2 by norm_num)
  have hsub : latticeCube z r ⊆ latticeCube z (2 ^ (n + 1)) := fun v hv ↦
    (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
      (((mem_latticeCube_iff_dist_le _ _ (by linarith)).mp hv).trans hhigh.le)
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ cube_weight_nonneg _ _)
    _ ≤ _ := cubeSum_dyadic hd (n + 1) y z
    _ ≤ (5 : ℝ)^d * (r * 2)^4 := by rw [pow_succ (2 : ℝ) n]; gcongr
    _ = _ := by ring

end BRW
