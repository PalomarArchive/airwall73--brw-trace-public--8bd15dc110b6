module

public import BRW.MergedExteriorGreen

@[expose] public section

/-! Uniform relative one-step errors in the Green kernel when the pole
is outside the doubled annulus. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

theorem step_gradient (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z x : Site d, ∀ a : Dir d,
      |g z (x+dirVec a) - g z x| ≤ C * g z x / (1+dist z x) := by
  obtain ⟨c,_,hc,_,hl⟩ := g_compare (d := d) hd
  choose K hK h using gradient hd (0 : Site d)
  let B := 1 + ∑ a, K a
  have hs : 0 ≤ ∑ a, K a := sum_nonneg fun i _ ↦ (hK i).le
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B/c,by positivity,fun z x a ↦ ?_⟩
  have ht : |g z (x+dirVec a) - g z x| ≤ K a/(1+dist z x)^(d-1) := by
    have hh := h a (z-x)
    rw [abs_sub_comm,g_real hd,g_real hd] at hh
    rw [g_real hd,g_real hd,← dist_sub_right z x x,sub_self]
    simpa only [sub_add_eq_sub_sub,zero_add,sub_zero] using hh
  have hB : K a ≤ B :=
    (single_le_sum (f := K) (fun i _ ↦ (hK i).le) (mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ht.trans ?_
  rw [show d-1 = d-2+1 by omega,pow_succ,div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ B/(1+dist z x)^(d-2) := by gcongr
    _ = B/c * (c/(1+dist z x)^(d-2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl z x).1 (by positivity)

theorem on_band (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z x : Site d, 6*R ≤ dist z 0 →
      dist x 0 ≤ 3*R →
      g z x ≤ C*g z 0 ∧ ∀ i : Fin d,
        |g z (x+unit i) - g z x| ≤ C*g z 0/R ∧
        |g z (x-unit i) - g z x| ≤ C*g z 0/R := by
  obtain ⟨_,B,_,hB,hb⟩ := uniform_ratio (d := d) hd
  obtain ⟨K,hK,hk⟩ := step_gradient (d := d) hd
  refine ⟨B + K*B,by positivity,fun R hR z x hz hx ↦ ?_⟩
  have hu := (hb R hR z x hz hx).2
  have h₀ := g_pos hd z 0
  have hp := g_pos hd z x
  have hr := zero_lt_one.trans_le hR
  have h (a : Dir d) : |g z (x+dirVec a) - g z x| ≤ (B+K*B)*g z 0/R := by
    refine (hk z x a).trans ?_
    apply div_le_div₀ (by positivity) _ hr (by linarith [dist_triangle z x 0])
    rw [add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu hK.le).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) h₀.le),fun i ↦ ?_⟩
  simpa only [dirVec_eq_unit,dirVec_eq_neg_unit,sub_eq_add_neg] using
    And.intro (h (i,true)) (h (i,false))

end BRW.Merged.Capacity.Exterior
