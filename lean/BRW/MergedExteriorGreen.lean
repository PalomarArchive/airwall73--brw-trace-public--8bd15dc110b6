module

public import BRW.MergedCapacity

@[expose] public section

/-! Uniform Green estimates on and away from a cube.
The two distance cutoffs leave one fixed annulus for comparison. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

private theorem ratio_algebra {A B a b : ℝ} (k : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) (h : b ≤ 2*a) :
    A/a^k ≤ (A*2^k/B) * (B/b^k) := by
  rw [show A*2^k/B*(B/b^k) = A*2^k/b^k by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h _) hA.le

theorem uniform_ratio (hd : 5 ≤ d) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ R : ℝ, 1 ≤ R → ∀ z x : Site d,
      6*R ≤ dist z 0 → dist x 0 ≤ 3*R →
      b * g z 0 ≤ g z x ∧ g z x ≤ B * g z 0 := by
  obtain ⟨c,C,hc,hC,h⟩ := g_compare (d := d) hd
  let B := C*2^(d-2)/c
  have hb : 0 < B := by unfold B; positivity
  have hu (z x y : Site d) (hd : 1+dist z y ≤ 2*(1+dist z x)) :
      g z x ≤ B * g z y :=
    (h z x).2.trans ((ratio_algebra _ (by positivity) (by positivity) hC hc hd).trans
      (mul_le_mul_of_nonneg_left (h z y).1 hb.le))
  refine ⟨B⁻¹,B,by positivity,hb,fun R _ z x hz hx ↦ ?_⟩
  rw [inv_mul_le_iff₀ hb]
  exact ⟨hu z 0 x (by linarith [dist_triangle z 0 x,dist_comm x 0]),
    hu z x 0 (by linarith [dist_triangle z x 0])⟩

theorem radial (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Site d,
      (dist x 0 ≤ 3*r → c/r^(d-2) ≤ g x 0) ∧
      (r/2 ≤ dist x 0 → g x 0 ≤ C/r^(d-2)) := by
  obtain ⟨c,C,hc,hC,h⟩ := g_compare (d := d) hd
  refine ⟨c/4^(d-2),C*2^(d-2),by positivity,by positivity,fun r hr x ↦ ?_⟩
  have hr' := zero_lt_one.trans_le hr
  constructor
  · intro hx
    refine le_trans ?_ (h x 0).1
    rw [div_div,← mul_pow]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · intro hx
    refine (h x 0).2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le (by linarith) _) hC.le

end BRW.Merged.Capacity.Exterior
