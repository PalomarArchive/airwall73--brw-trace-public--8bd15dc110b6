module

public import BRW.MergedExteriorBand

@[expose] public section

/-! A compact transition from zero to one, built from one-dimensional
quadratic ramps. The upper bound on the second difference is preserved
when we truncate from above. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ}

def ramp (R t : ℝ) := (max (t-R) 0)^2 + (max (-t-R) 0)^2

def excess (R : ℝ) (x : Site d) := ∑ i, ramp R (x i)

def cap (R : ℝ) (x : Site d) := min (excess R x) (R^2)

def mask (R : ℝ) (x : Site d) := cap R x / R^2

private theorem taylor (u t : ℝ) :
    (max (u+t) 0)^2 ≤ (max u 0)^2 + 2*max u 0*t + t^2 := by
  rcases le_total 0 u with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (u+t) with ha|ha
    · rw [max_eq_left ha]; exact le_of_eq (by ring)
    · rw [max_eq_right ha]; nlinarith [sq_nonneg (u+t)]
  · rw [max_eq_right h]
    rcases le_total 0 (u+t) with ha|ha
    · rw [max_eq_left ha]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ u+2*t)]
    · rw [max_eq_right ha]; nlinarith [sq_nonneg t]

theorem ramp_step (R x t : ℝ) :
    ramp R (x+t) ≤ ramp R x + 2*(max (x-R) 0 - max (-x-R) 0)*t + 2*t^2 := by
  dsimp only [ramp]
  rw [show x+t-R = x-R+t by ring,show -(x+t)-R = -x-R+(-t) by ring]
  linarith only [taylor (x-R) t,taylor (-x-R) (-t)]

theorem ramp_nonneg (R x : ℝ) : 0 ≤ ramp R x := by unfold ramp; positivity

theorem ramp_le (R : ℝ) (x : Site d) (i : Fin d) : ramp R (x i) ≤ excess R x :=
  single_le_sum (f := fun j ↦ ramp R (x j)) (fun j _ ↦ ramp_nonneg R (x j)) (mem_univ i)

theorem cap_le (R : ℝ) (x : Site d) : cap R x ≤ R^2 := min_le_right ..

theorem mask_mem {R : ℝ} (hR : 0 < R) (x : Site d) : 0 ≤ mask R x ∧ mask R x ≤ 1 := by
  have hf : 0 ≤ excess R x := sum_nonneg fun _ _ ↦ ramp_nonneg _ _
  exact ⟨div_nonneg (le_min hf (sq_nonneg R)) (sq_nonneg R),
    (div_le_one (by positivity)).mpr (cap_le ..)⟩

theorem mask_zero (R : ℝ) (x : Site d) (hx : dist x 0 ≤ R) : mask R x = 0 := by
  have hz : excess R x = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    have ht := (dist_le_pi_dist x (0 : Site d) i).trans hx
    simp only [Pi.zero_apply,Int.dist_eq',sub_zero,Int.cast_abs,abs_le] at ht
    unfold ramp
    rw [max_eq_right (by linarith : (x i : ℝ)-R ≤ 0),
      max_eq_right (by linarith : -(x i : ℝ)-R ≤ 0)]
    norm_num
  simp [mask,cap,hz,min_eq_left (sq_nonneg R)]

theorem mask_one {R : ℝ} (hR : 0 < R) (x : Site d) (hx : 2*R < dist x 0) :
    mask R x = 1 := by
  have hl : R^2 ≤ excess R x := by
    by_contra! he
    apply hx.not_ge
    refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
    have h := (ramp_le R x i).trans_lt he
    simp only [Pi.zero_apply,Int.dist_eq',sub_zero,Int.cast_abs,abs_le]
    unfold ramp at h
    have hp : max ((x i : ℝ)-R) 0 < R := by nlinarith [sq_nonneg (max (-(x i : ℝ)-R) 0)]
    have hn : max (-(x i : ℝ)-R) 0 < R := by nlinarith [sq_nonneg (max ((x i : ℝ)-R) 0)]
    constructor <;> linarith [(max_lt_iff.mp hp).1,(max_lt_iff.mp hn).1]
  rw [mask,cap,min_eq_right hl,div_self (by positivity)]

end BRW.Merged.Capacity.Exterior
