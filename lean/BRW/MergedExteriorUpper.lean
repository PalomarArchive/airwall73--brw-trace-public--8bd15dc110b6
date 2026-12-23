module

public import BRW.MergedExteriorUpperError

@[expose] public section

/-! Upper control of a distant hitting probability by the common
annulus mass. This uses only the sign of the charge off the target. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem upper (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ (p : CriticalOffspring) (Q : Finset (Site d)),
      Q ⊆ latticeCube 0 R → ∀ z : Site d, 6*R ≤ dist z 0 →
        hit Q p z ≤ C * g z 0/R^2 * volume Q p R := by
  obtain ⟨C,hC,h⟩ := gap (d := d) hd
  refine ⟨C,hC,fun R hR p Q hQ z hz ↦ ?_⟩
  have hp : 0 < R := by linarith
  refine upper_test hd Q p R _ z (test R z) (test_range hp z) fun x ↦ ?_
  have hv : test R z x * charge Q p x ≤ 0 := by
    by_cases hx : x ∈ Q
    · have h₀ := (mem_latticeCube_iff_dist_le _ _ hp.le).mp (hQ hx)
      rw [test,mask_zero R x (by rwa [dist_comm]),zero_mul,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (test_range hp z x).1
      (sub_nonpos.mpr (ENNReal.toReal_mono (one_finite Q p x) (deficit Q p hx).1))
  let a := if x ∈ band d R then C*g z 0/R^2 else 0
  let b : ℝ := if x = z then 1 else 0
  have hb : mask R x * (g z x - P (g z) x) = b := by
    rw [P_green' hd]
    unfold b
    split
    next he => subst x; rw [mask_one hp z (by linarith),mul_one]
    next => rw [mul_zero]
  have ha : P (test R z) x - test R z x ≤ a - b := by
    change P (test R z) x - mask R x*g z x ≤ _
    rw [← hb]
    unfold a
    linarith only [h R hR z hz x]
  calc
    _ ≤ (a-b) * hit Q p x := by
      unfold skew
      linarith only [hv,mul_le_mul_of_nonneg_right ha (hit_nonneg Q p x)]
    _ = _ := by
      unfold a b source
      rw [sub_mul]
      split_ifs <;> subst_vars <;> simp

end BRW.Merged.Capacity.Exterior
