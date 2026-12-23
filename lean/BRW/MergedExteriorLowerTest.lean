module

public import BRW.MergedExteriorBarrier

@[expose] public section

/-! Conditions giving a lower bound from the annular mass.
No normalization by the mass of the target is necessary. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem barrier_test (hd : 5 ≤ d) (Q : Finset (Site d)) (p : CriticalOffspring)
    (R α : ℝ) (z : Site d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ x, 0 < potential z a b x → x ≠ 0 ∧
      |charge Q p x| ≤ b/2*g x 0*hit Q p x)
    (hs : ∀ x ∈ band d R, 0 < potential z a b x ∧ α ≤ b/2*g x 0*g z x) :
    α * volume Q p R ≤ hit Q p z := by
  refine lower_test hd Q p R α z _ (barrier_le z ha hb) fun x ↦ ?_
  by_cases hp : 0 < potential z a b x
  · obtain ⟨hx,hf⟩ := hc x hp
    apply le_trans _ (positive_case hd Q p z ha hb x hx hp hf)
    unfold source
    refine sub_le_sub ?_ le_rfl
    split
    next hm => exact mul_le_mul_of_nonneg_right (hs x hm).2 (hit_nonneg Q p x)
    next => exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (g_nonneg ..))
                      (g_nonneg ..)) (hit_nonneg Q p x)
  have hm : x ∉ band d R := fun hx ↦ hp (hs x hx).1
  have hv : barrier z a b x = 0 := max_eq_right (not_lt.mp hp)
  have h₁ : 0 ≤ P (barrier z a b) x := by
    unfold P
    exact div_nonneg (sum_nonneg fun i _ ↦ add_nonneg (barrier_le z ha hb _).1
      (barrier_le z ha hb _).1) (by positivity)
  have h₂ : 0 ≤ (if x=z then hit Q p z else 0) := by
    split
    · exact hit_nonneg ..
    · exact le_rfl
  rw [skew,source,ite_eq_right hm,hv,zero_mul]
  exact sub_le_sub_left ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
    (hit_nonneg Q p x)).trans h₂) _

end BRW.Merged.Capacity.Exterior
