module

public import BRW.MergedExteriorMask

@[expose] public section

/-! First and second coordinate differences of the cutoff.
At the outer edge only an upper bound on the second difference is needed. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem changes (R : ℝ) (x : Site d) (i : Fin d) :
    excess R (x+unit i) - excess R x = ramp R ((x i:ℝ)+1) - ramp R (x i) ∧
    excess R (x-unit i) - excess R x = ramp R ((x i:ℝ)-1) - ramp R (x i) := by
  simp only [excess,← sum_sub_distrib]
  constructor
  all_goals
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [unit]
    · intro j _ hj; simp [unit, Pi.single_eq_of_ne hj]

omit [NeZero d] in
theorem cap_step {R : ℝ} (hR : 1 ≤ R) (x : Site d) (i : Fin d) :
    cap R (x+unit i) - cap R x ≤ 4*R ∧ cap R (x-unit i) - cap R x ≤ 4*R ∧
    (cap R (x+unit i) - cap R x) + (cap R (x-unit i) - cap R x) ≤ 4 := by
  have ha := cap_le R (x+unit i)
  have hb := cap_le R (x-unit i)
  rcases le_total (R^2) (excess R x) with h|h
  · rw [show cap R x = R^2 from min_eq_right h]
    exact ⟨by linarith,by linarith,by linarith⟩
  rw [show cap R x = excess R x from min_eq_left h]
  have h₁ : cap R (x+unit i) ≤ excess R (x+unit i) := min_le_left ..
  have h₂ : cap R (x-unit i) ≤ excess R (x-unit i) := min_le_left ..
  have he := (ramp_le R x i).trans h
  unfold ramp at he
  let a := max ((x i:ℝ)-R) 0
  let b := max (-(x i:ℝ)-R) 0
  have h₀ : 0 ≤ a := le_max_right ..
  have h₃ : 0 ≤ b := le_max_right ..
  have h₄ : a ≤ R := by unfold a; nlinarith [sq_nonneg b]
  have h₅ : b ≤ R := by unfold b; nlinarith [sq_nonneg a]
  have hu := ramp_step R (x i) 1
  have hv := ramp_step R (x i) (-1)
  rw [← sub_eq_add_neg] at hv
  obtain ⟨hc,hd⟩ := changes R x i
  refine ⟨?_,?_,?_⟩ <;> linarith only [hc,hd,hu,hv,h₀,h₁,h₂,h₃,h₄,h₅,hR]

omit [NeZero d] in
theorem mask_bounds {R : ℝ} (hR : 1 ≤ R) (x : Site d) (i : Fin d) :
    |mask R (x+unit i) - mask R x| ≤ 4/R ∧
    |mask R (x-unit i) - mask R x| ≤ 4/R ∧
    (mask R (x+unit i) - mask R x) + (mask R (x-unit i) - mask R x) ≤ 4/R^2 := by
  have hp := zero_lt_one.trans_le hR
  obtain ⟨ha,hb,he⟩ := cap_step hR x i
  have hc := (cap_step hR (x+unit i) i).2.1
  have hd := (cap_step hR (x-unit i) i).1
  rw [add_sub_cancel_right] at hc
  rw [sub_add_cancel] at hd
  have h : 4/R = 4*R/R^2 := by field_simp
  simp only [mask,← sub_div,← add_div,abs_div,abs_of_nonneg (sq_nonneg R)]
  rw [h]
  exact ⟨div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,ha⟩) (sq_nonneg R),
    div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,hb⟩) (sq_nonneg R),
    div_le_div_of_nonneg_right he (sq_nonneg R)⟩

end BRW.Merged.Capacity.Exterior
