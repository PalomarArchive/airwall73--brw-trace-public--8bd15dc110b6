module

public import BRW.MergedAnnulusTranslation
public import BRW.MergedCapacityGreen
public import BRW.MergedGreenTimeUpper

@[expose] public section

/-! Sum over the changed lattice sites only. This proof of the linear
translation error does not use Green function gradient estimates. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical Topology ENNReal

namespace BRW.Merged.Boundary
open Simplified Capacity

theorem change_bound {α : Type*} [DecidableEq α] {A B D : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (ha : A \ B ⊆ D) (hb : B \ A ⊆ D) :
    |∑ x ∈ A, f x - ∑ x ∈ B, f x| ≤ ∑ x ∈ D, f x := by
  have h {S T : Finset α} (hs : S \ T ⊆ D) :
      ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x + ∑ x ∈ D, f x := by
    rw [← sum_inter_add_sum_sdiff S T]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ ↦ hf x))
      (sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ hf x)
  exact abs_le.mpr ⟨by linarith [h hb],by linarith [h ha]⟩

variable {d : ℕ} [NeZero d]

theorem as_sum (hd : 5 ≤ d) (R : ℕ) (x : Site d) :
    (annulusGreen R x).toReal = ∑ z ∈ shifted x R, g 0 z := by
  rw [annulusGreen, ENNReal.toReal_sum (fun z _ ↦ g_finite hd x z),shifted,sum_image]
  · refine sum_congr rfl fun z _ ↦ ?_
    change g x z = _
    rw [g_real hd,g_real hd,zero_sub,neg_sub]
  · exact fun _ _ _ _ h ↦ sub_left_inj.mp h

theorem linear_error (hd : 5 ≤ d) (x : Site d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop,
      |(annulusGreen R x).toReal - (annulusGreen R (0 : Site d)).toReal| ≤ B*(R:ℝ) := by
  obtain ⟨C,hC,hc⟩ := translation x
  obtain ⟨K,hK,h⟩ := Heat.green_from_bands (d := d) (by omega)
  have hg (z : Site d) : g 0 z ≤ K / (1+dist 0 z)^(d-2) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h 0 z)
    rwa [ENNReal.toReal_ofReal (by positivity)] at ht
  refine ⟨C*K*2^(d-2),by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with R hR hr
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have he : shifted (0 : Site d) R = spineAnnulus d R := by simp [shifted]
  rw [as_sum hd,as_sum hd,he]
  refine (change_bound (D := changed x R) (g_nonneg 0) subset_union_left subset_union_right).trans ?_
  calc
    _ ≤ ∑ _z ∈ changed x R, K / ((R:ℝ)/2)^(d-2) := by
      refine sum_le_sum fun z hz ↦ (hg z).trans (div_le_div_of_nonneg_left hK.le
        (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _))
      linarith [(hR.2 z hz).1]
    _ ≤ C * (R:ℝ)^(d-1) * (K / ((R:ℝ)/2)^(d-2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hR.1 (by positivity)
    _ = _ := by
      rw [div_pow,show d-1=d-2+1 by omega,pow_succ]
      field_simp

end BRW.Merged.Boundary
