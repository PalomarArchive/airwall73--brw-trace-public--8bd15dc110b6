module

public import BRW.MergedExteriorDual

@[expose] public section

/-! The same finite annulus serves as the comparison measure for
both sides of the hitting estimate. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

def band (d : ℕ) (R : ℝ) : Finset (Site d) :=
  (latticeCube 0 (3*R)).filter fun x ↦ R/2 ≤ dist x 0

omit [NeZero d] in
theorem mem_band {R : ℝ} (hr : 0 ≤ R) (x : Site d) :
    x ∈ band d R ↔ R/2 ≤ dist x 0 ∧ dist x 0 ≤ 3*R := by
  rw [band,mem_filter,mem_latticeCube_iff_dist_le _ _ (by positivity),dist_comm (0 : Site d),and_comm]

def volume (Q : Finset (Site d)) (p : CriticalOffspring) (R : ℝ) :=
  ∑ x ∈ band d R, hit Q p x

theorem vol_nonneg (Q : Finset (Site d)) (p : CriticalOffspring) (R : ℝ) :
    0 ≤ volume Q p R := sum_nonneg fun _ _ ↦ hit_nonneg Q p _

def source (Q : Finset (Site d)) (p : CriticalOffspring) (R a : ℝ) (z x : Site d) :=
  (if x ∈ band d R then a*hit Q p x else 0) - (if x=z then hit Q p z else 0)

theorem source_sum (Q : Finset (Site d)) (p : CriticalOffspring) (R a : ℝ) (z : Site d) :
    HasSum (source Q p R a z) (a * volume Q p R - hit Q p z) := by
  have h : HasSum (fun x ↦ if x ∈ band d R then a*hit Q p x else 0)
      (a * volume Q p R) := by
    unfold volume
    rw [mul_sum]
    have he : (∑ x ∈ band d R, a * hit Q p x) =
        ∑ x ∈ band d R, if x ∈ band d R then a * hit Q p x else 0 :=
      sum_congr rfl fun x hx ↦ (ite_eq_left hx).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun x hx ↦ ite_eq_right hx
  exact h.sub (hasSum_ite_eq z (hit Q p z))

def skew (Q : Finset (Site d)) (p : CriticalOffspring) (v : Site d → ℝ) (x : Site d) :=
  v x * charge Q p x - (v x - P v x)*hit Q p x

theorem upper_test (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring)
    (R a : ℝ) (z : Site d) (v : Site d → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ g z x)
    (h : ∀ x, skew Q p v x ≤ source Q p R a z x) : hit Q p z ≤ a * volume Q p R :=
  sub_nonneg.mp (hasSum_le h (duality hd Q p z v hv) (source_sum Q p R a z))

theorem lower_test (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring)
    (R a : ℝ) (z : Site d) (v : Site d → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ g z x)
    (h : ∀ x, source Q p R a z x ≤ skew Q p v x) : a * volume Q p R ≤ hit Q p z :=
  sub_nonpos.mp (hasSum_le h (source_sum Q p R a z) (duality hd Q p z v hv))

end BRW.Merged.Capacity.Exterior
