module

public import BRW.SimplifiedStoppedForest
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! Successive selected batches in the finite forest of Lemma 5.2. The
stopping recurrence is uniform in the new list of pending root sites. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Simplified
open Exploration
open private ordinaryBondAvoidance_mem_Icc from BRW.ProofEmptyBondOccupation

/-- On avoidance, accumulating more than j single-round caps has probability at
most two to the power minus j, uniformly over the full list of starting sites. -/
theorem forest_rounds_tail (p : CriticalOffspring) : ∃ A : ℝ, 0 < A ∧
    ∀ (z b e : Site 5) (r : ℝ), 1 ≤ r → (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
      ∀ (j : ℕ) (xs : List (Site 5)), forestAverage p (latticeCube z r) b e xs
        (tailTest (j*(A*r^3+1)) 0) ≤ (ENNReal.ofReal (1/2))^j := by
  obtain ⟨A,hA,hhalf⟩ := forestAverage_round_le_half p
  refine ⟨A,hA,fun z b e r hr ha hb he j ↦ ?_⟩
  let u := A*r^3
  let Q := latticeCube z r
  let d := ENNReal.ofReal (1/2)
  have hu : 0 < u := by dsimp [u]; positivity
  induction j with
  | zero =>
    intro xs
    apply (forestAverage_mono p b e xs (g := fun _ ↦ 1) (fun s ↦ ?_)).trans
    · simp [forestAverage_const]
    · unfold tailTest; split_ifs <;> simp
  | succ j ih =>
    intro xs
    let k := batchLength (bondHit p b e) 0 xs
    let active := xs.take k
    let reserve := xs.drop k
    let M := (active.map (bondHit p b e)).sum
    have hm : M ≤ 2 ∧ (reserve ≠ [] → 1 ≤ M) := by
      simpa only [zero_add,M,active,reserve,k] using batchLength_mass (bondHit p b e)
        (fun x ↦ sub_le_self _ (ordinaryBondAvoidance_mem_Icc p b e x).1) xs 0 (by norm_num)
    have hpart : active++reserve = xs := List.take_append_drop ..
    let h := (j:ℝ)*(u+1)
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hnew : ((j+1 : ℕ):ℝ)*(A*r^3+1) = h+(u+1) := by dsimp [h,u]; push_cast; ring
    rw [hnew,forestAverage_size_limit]
    apply iSup_le; intro N
    change forestAverage p Q b e xs (cappedTest (h+(u+1)) N 0) ≤ d^(j+1)
    rw [← hpart]
    apply (stopped_round p b e u h (d^j) ih hh N 0 active reserve (1≤M) hm.2
      (by simp; linarith : ‖tallyVector (0 : Tally Q)‖ ≤ u+1)).trans
    rw [pow_succ]
    exact mul_le_mul_right (hhalf active z b e r hr ha hb he hm.1) _

/-- The finite-forest paragraph of Lemma 5.2, with constants uniform in
the number and positions of all ordinary roots, the cube, and its specified bond. -/
theorem forestHoleTail (p : CriticalOffspring) : ForestHoleTail p := by
  obtain ⟨A,hA,hgeom⟩ := forest_rounds_tail p
  let c := Real.log 2 / (A+1)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < A+1 := by linarith
  have hc : 0 < c := div_pos hlog hden
  refine ⟨2,c,by norm_num,hc,fun n x z b e r t hr ht ha hb he ↦ ?_⟩
  let j := ⌊t/(A+1)⌋₊
  have hj : (j:ℝ) ≤ t/(A+1) := Nat.floor_le (by positivity)
  have hj' : t/(A+1) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hcap : (j:ℝ)*(A*r^3+1) ≤ t*r^3 := by
    calc
      _ ≤ (j:ℝ)*((A+1)*r^3) := by gcongr; nlinarith [one_le_pow₀ hr (n := 3)]
      _ = ((j:ℝ)*(A+1))*r^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp hj) (by positivity)
  rw [forestHole_eq_average p x z b e r t (by positivity)]
  apply (forestAverage_mono p b e _ (g := tailTest ((j:ℝ)*(A*r^3+1)) 0) (fun s ↦ ?_)).trans
  · apply (hgeom z b e r hr ha hb he j (List.ofFn x)).trans
    have hpow : (1/2 : ℝ)^j = Real.exp ((j:ℝ)*(-Real.log 2)) := by
      rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),hpow]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_exp]
    have hm := mul_le_mul_of_nonneg_left hj'.le hlog.le
    dsimp only [c]
    linarith [show Real.log 2 / (A+1) * t = Real.log 2 * (t/(A+1)) by ring]
  · unfold tailTest
    split_ifs <;> first | rfl | exact zero_le | (expose_names; simp_all; linarith)

end BRW.Simplified
