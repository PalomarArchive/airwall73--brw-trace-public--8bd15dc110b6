module

public import BRW.MergedExteriorPoisson
public import BRW.MergedExteriorBand

@[expose] public section

/-! A lower test for a nonlinear hitting probability. The positive part
removes the region containing the target. The correction pays for the
nonlinear defect and leaves a positive source on the comparison annulus. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

def potential (z : Site d) (a b : ℝ) (x : Site d) :=
  g z x - a * g x 0 - b * correction z x

def barrier (z : Site d) (a b : ℝ) (x : Site d) := max (potential z a b x) 0

theorem barrier_le (z : Site d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Site d) :
    0 ≤ barrier z a b x ∧ barrier z a b x ≤ g z x := by
  refine ⟨le_max_right ..,max_le ?_ (g_nonneg ..)⟩
  exact (sub_le_self _ (mul_nonneg hb (correction_nonneg ..))).trans
    (sub_le_self _ (mul_nonneg ha (g_nonneg ..)))

theorem potential_eq (hd : 5 ≤ d) (z : Site d) (a b : ℝ) (x : Site d) (hx : x ≠ 0) :
    potential z a b x - P (potential z a b) x =
      (if x = z then 1 else 0) - b * (g z x * g x 0) := by
  have hh : g x 0 - P (fun y ↦ g y 0) x = 0 := (P_green hd x 0).trans (ite_eq_right hx)
  unfold potential
  rw [P_sub,P_sub,P_smul,P_smul]
  linarith only [P_green' hd x z,congrArg (a * ·) hh,congrArg (b * ·) (equation hd z x)]

theorem positive_case (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring)
    (z : Site d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Site d) (hx : x ≠ 0)
    (hp : 0 < potential z a b x)
    (hf : |charge Q p x| ≤ b/2 * g x 0 * hit Q p x) :
    b/2 * g x 0 * g z x * hit Q p x - (if x = z then hit Q p z else 0) ≤
      skew Q p (barrier z a b) x := by
  obtain ⟨hv,hu⟩ := barrier_le z ha hb x
  have he : barrier z a b x = potential z a b x := max_eq_left hp.le
  have hm : P (potential z a b) x ≤ P (barrier z a b) x :=
    P_mono _ _ (fun _ ↦ le_max_left ..) _
  have ht : barrier z a b x - P (barrier z a b) x ≤
      (if x = z then 1 else 0) - b * (g z x * g x 0) := by
    rw [he,← potential_eq hd z a b x hx]
    exact sub_le_sub_left hm _
  have heq : (if x = z then 1 else 0) * hit Q p x = (if x = z then hit Q p z else 0) := by
    split <;> simp [*]
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (charge Q p x)) hv
  have h₂ := mul_le_mul hu hf (abs_nonneg _) (g_nonneg z x)
  unfold skew
  linarith only [heq,h₁,h₂,mul_le_mul_of_nonneg_right ht (hit_nonneg Q p x)]

end BRW.Merged.Capacity.Exterior
