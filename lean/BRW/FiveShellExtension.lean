module

public import BRW.FiveDimensionalEstimates
public import BRW.CubeSum

@[expose] public section

/-! The finite inner region in Theorem 4.11, Step 4. This converts the
eventual dyadic shell estimate into the all-shell bound used by
`energy_lower_bound`. -/

noncomputable section
open LatticeProb
open scoped BigOperators Classical

namespace BRW.Five

/-- Lemma `lem:shell` only for scales at or beyond the random cutoff.
The deterministic statement is at one sample. -/
def EventualShellEnergy (D : Observations 5) (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ) : Prop :=
  ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ (n k : ℕ), K ≤ k → ∀ (s : Finset Bond),
    (∀ b ∈ s, b ∈ Set.range (@project D) ∧ shellIndex b = k) →
    ∑ b ∈ s, terminals D b ^ 2 * drop (h n) b ^ 2 ≤
      C * ((2 : ℝ) ^ k) ^ ((9 : ℝ) / 10) * (Real.log ((2 : ℝ) ^ k)) ^ 3 * E n

/-- Every finite collection of distinct projected bonds contributes at most
the total (unoriented) energy. There is no multiplicity in this condition. -/
def FiniteBondEnergy (D : Observations 5) (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ n (s : Finset Bond), (∀ b ∈ s, b ∈ Set.range (@project D)) →
    ∑ b ∈ s, drop (h n) b ^ 2 ≤ E n

private theorem inner_bond_cover (D : Observations 5) (hg : CandidateGeometry D) (K : ℕ) :
    ∃ B : Finset Bond, ∀ b ∈ Set.range (@project D), shellIndex b < K → b ∈ B := by
  let R := (2 : ℝ) ^ K + 1
  let Q := latticeCube (0 : Site 5) R
  refine ⟨(Q ×ˢ Q).image (fun p ↦ s(p.1,p.2)), ?_⟩
  rintro _ ⟨e, rfl⟩ hk
  let b := project e
  have hfloor : ⌊dist (bondEnds b).1 0⌋₊ < (2 : ℕ) ^ K :=
    Nat.lt_pow_of_log_lt (by norm_num) hk
  have hx : dist (bondEnds b).1 0 < (2 : ℝ) ^ K := by
    exact_mod_cast (Nat.floor_lt' (by positivity : (2 : ℕ)^K ≠ 0)).mp hfloor
  have hz : dist (bondEnds b).2 0 ≤ R := by
    have hs := (hg e).2
    have hh := dist_triangle (bondEnds b).2 (bondEnds b).1 (0 : Site 5)
    rw [dist_comm (bondEnds b).2 (bondEnds b).1] at hh
    change dist (bondEnds b).1 (bondEnds b).2 ≤ 1 at hs
    unfold R
    linarith
  have hQ (x : Site 5) (hh : dist x 0 ≤ R) : x ∈ Q :=
    (mem_latticeCube_iff_dist_le 0 x (by unfold R; positivity)).mpr (by rwa [dist_comm (0 : Site 5) x])
  exact Finset.mem_image.mpr ⟨((bondEnds b).1,(bondEnds b).2),
    Finset.mem_product.mpr ⟨hQ _ (by unfold R; linarith), hQ _ hz⟩, bondEnds_mk b⟩

theorem shellEnergy_of_eventual (D : Observations 5) (h : ℕ → Site 5 → ℝ) (E : ℕ → ℝ)
    (hg : CandidateGeometry D) (hpart : FiniteBondEnergy D h E)
    (hs : EventualShellEnergy D h E) : ShellEnergy D h E := by
  obtain ⟨K, C, hC, hfar⟩ := hs
  obtain ⟨B, hB⟩ := inner_bond_cover D hg K
  let L := ∑ b ∈ B, terminals D b ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE (n : ℕ) : 0 ≤ E n := by simpa using hpart n ∅ (by simp)
  refine ⟨C + L, by positivity, ?_⟩
  intro n k s hsk
  let A := ((2 : ℝ) ^ ((9 : ℝ) / 10)) ^ k
  have hA : 1 ≤ A := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hk3 : 0 ≤ (k : ℝ)^3 := by positivity
  have hfac : 1 ≤ A * ((k:ℝ)^3+1) := one_le_mul_of_one_le_of_one_le hA (by linarith)
  by_cases hk : K ≤ k
  · have hpow : ((2 : ℝ) ^ k) ^ ((9 : ℝ) / 10) = A := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (k : ℝ),
        Real.rpow_mul_natCast (by norm_num)]
    have hlog : (Real.log ((2 : ℝ) ^ k)) ^ 3 ≤ (k : ℝ) ^ 3 + 1 := by
      rw [Real.log_pow]
      have hl2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
      have hlpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hz : (k : ℝ) * Real.log 2 ≤ (k : ℝ) := by
        simpa using (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) k))
      exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hlpos) hz 3).trans
        (le_add_of_nonneg_right zero_le_one)
    have ht := hfar n k hk s hsk
    rw [hpow] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (hE n))
    calc
      _ ≤ C * A * ((k:ℝ)^3+1) := mul_le_mul_of_nonneg_left hlog (mul_nonneg hC.le (by linarith))
      _ = C * (A * ((k:ℝ)^3+1)) := mul_assoc .. 
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (by linarith)
  · have hN (b) (hb : b ∈ s) : terminals D b ^ 2 ≤ L := by
      apply Finset.single_le_sum (f := fun u ↦ terminals D u ^ 2) (fun _ _ ↦ sq_nonneg _)
      exact hB b (hsk b hb).1 ((hsk b hb).2 ▸ lt_of_not_ge hk)
    calc
      _ ≤ ∑ b ∈ s, L * drop (h n) b ^ 2 := Finset.sum_le_sum fun b hb ↦
        mul_le_mul_of_nonneg_right (hN b hb) (sq_nonneg _)
      _ = L * ∑ b ∈ s, drop (h n) b ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ L * E n := mul_le_mul_of_nonneg_left (hpart n s (fun b hb ↦ (hsk b hb).1)) hL
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hE n)
        calc
          L ≤ C + L := le_add_of_nonneg_left hC.le
          _ ≤ (C + L) * (A * ((k:ℝ)^3+1)) := le_mul_of_one_le_right (by positivity) hfac

end BRW.Five
