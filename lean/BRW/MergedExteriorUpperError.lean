module

public import BRW.MergedExteriorGradient
public import BRW.MergedExteriorDifferences

@[expose] public section

/-! The product of a Green kernel with the cutoff. The first differences
of the two factors cost one power of R each. -/

noncomputable section
open LatticeProb Finset MeasureTheory
open scoped ENNReal Classical Topology
namespace BRW.Merged.Capacity.Exterior
variable {d : ℕ} [NeZero d]

def test (R : ℝ) (z x : Site d) := mask R x * g z x

theorem test_range {R : ℝ} (hR : 0 < R) (z x : Site d) :
    0 ≤ test R z x ∧ test R z x ≤ g z x :=
  ⟨mul_nonneg (mask_mem hR x).1 (g_nonneg ..),
    mul_le_of_le_one_left (g_nonneg ..) (mask_mem hR x).2⟩

omit [NeZero d] in
private theorem dist_pm (x : Site d) (i : Fin d) :
    dist x (x+unit i) ≤ 1 ∧ dist x (x-unit i) ≤ 1 := by
  constructor
  all_goals
    refine (dist_pi_le_iff zero_le_one).mpr fun j ↦ ?_
    by_cases h : j = i
    · subst j; simp [unit]
    · simp [unit,Pi.single_eq_of_ne h]

omit [NeZero d] in
theorem flat {R : ℝ} (hR : 2 ≤ R) (x : Site d) (hx : x ∉ band d R)
    (y : Site d) (hy : dist x y ≤ 1) : mask R y = mask R x := by
  have hp : 0 < R := by linarith
  rw [mem_band hp.le] at hx
  by_cases ha : R/2 ≤ dist x 0
  · have hb : 3*R < dist x 0 := lt_of_not_ge (fun h ↦ hx ⟨ha,h⟩)
    exact (mask_one hp y (by linarith [dist_triangle x y 0])).trans
      (mask_one hp x (by linarith)).symm
  exact (mask_zero R y (by linarith [dist_triangle y x 0,dist_comm x y])).trans
    (mask_zero R x (by linarith)).symm

private theorem one_axis {a b u v w B R : ℝ} (hR : 0 < R)
    (ha : |a| ≤ 4/R) (hb : |b| ≤ 4/R) (hs : a+b ≤ 4/R^2)
    (hu : |u-w| ≤ B/R) (hv : |v-w| ≤ B/R) (hw : 0 ≤ w) (hle : w ≤ B) :
    a*u + b*v ≤ 12*B/R^2 := by
  have hl := (le_abs_self (a*(u-w))).trans ((abs_mul ..).le.trans
    (mul_le_mul ha hu (abs_nonneg _) (by positivity)))
  have hr := (le_abs_self (b*(v-w))).trans ((abs_mul ..).le.trans
    (mul_le_mul hb hv (abs_nonneg _) (by positivity)))
  have he := mul_le_mul hs hle hw (by positivity)
  calc
    _ ≤ 4/R*(B/R) + 4/R*(B/R) + 4/R^2*B := by linarith
    _ = _ := by field_simp; ring

theorem gap (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R → ∀ z : Site d, 6*R ≤ dist z 0 → ∀ x,
      P (test R z) x - mask R x * P (g z) x ≤
        if x ∈ band d R then C * g z 0 / R^2 else 0 := by
  obtain ⟨C,hC,h⟩ := on_band (d := d) hd
  refine ⟨6*C,by positivity,fun R hR z hz x ↦ ?_⟩
  have hp : 0 < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [P,P,← mul_div_assoc,← sub_div,mul_sum,← sum_sub_distrib]
  split
  next hx =>
    obtain ⟨hle,hs⟩ := h R h₁ z x hz ((mem_band hp.le x).mp hx).2
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (b := ∑ _i : Fin d, 12*(C*g z 0)/R^2) (sum_le_sum ?_) ?_
    · intro i _
      obtain ⟨ha,hb,hc⟩ := mask_bounds h₁ x i
      exact le_trans (le_of_eq (by unfold test; ring))
        (one_axis hp ha hb hc (hs i).1 (hs i).2 (g_nonneg _ _) hle)
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_of_eq (by ring)
  next hx =>
    suffices h : (∑ i : Fin d, (test R z (x+unit i) + test R z (x-unit i) -
        mask R x * (g z (x+unit i) + g z (x-unit i)))) = 0 by rw [h,zero_div]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [test,test,flat hR x hx _ (dist_pm x i).1,flat hR x hx _ (dist_pm x i).2,mul_add,sub_self]

end BRW.Merged.Capacity.Exterior
