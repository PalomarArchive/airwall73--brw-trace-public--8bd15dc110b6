module

public import BRW.OccupationKernel
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRW

@[expose] public section

/-! Identify the transition masses of the spatial steps with the heat kernel
used in the lattice estimates. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory
open scoped ENNReal

variable {d : ℕ} [NeZero d]

private theorem srwStep_eq_dir_sum (z v : Site d) :
    srwStep z v =
      ∑' a : Dir d, if z = v - dirVec a then (2 * (d : ℝ≥0∞))⁻¹ else 0 := by
  classical
  simp only [srwStep, stepLaw, PMF.toMeasure_apply_eq_tsum, Set.indicator_apply,
    Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  simp [eq_sub_iff_add_eq, mul_comm]

/-- The sign in `y-v` makes the incoming-step recursion coincide with the
library's neighbour average at the displacement. -/
theorem srwMass_eq_srwHeat (n : ℕ) (y v : Site d) :
    srwMass n y v = ENNReal.ofReal (srwHeat d n (y-v)) := by
  classical
  induction n generalizing v with
  | zero =>
    by_cases h : y = v <;> simp [srwMass, h, sub_eq_zero]
  | succ n ih =>
    rw [srwMass, srwHeat_succ_eq_sum_dir]
    simp_rw [srwStep_eq_dir_sum, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    have hz (a : Dir d) : (∑' z : Site d, srwMass n y z *
        (if z = v - dirVec a then (2 * (d : ℝ≥0∞))⁻¹ else 0)) =
        ENNReal.ofReal (srwHeat d n (y - v + dirVec a)) * (2 * (d : ℝ≥0∞))⁻¹ := by
      simp [mul_ite, ih, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    simp_rw [hz]
    rw [ENNReal.tsum_mul_right, tsum_fintype,
      ENNReal.ofReal_div_of_pos (by have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => srwHeat_nonneg _ _)]
    simp [div_eq_mul_inv, ENNReal.ofReal_mul, ENNReal.ofReal_natCast]

omit [NeZero d] in
/-- The graph distance dominates the maximum coordinate distance. -/
theorem dist_le_graphNorm (y v : Site d) : dist y v ≤ (graphNorm (y-v) : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have hi := Finset.single_le_sum (f := fun j : Fin d ↦ ((y-v) j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [Int.dist_eq', Int.abs_eq_natAbs]
  exact_mod_cast hi

end BRW
