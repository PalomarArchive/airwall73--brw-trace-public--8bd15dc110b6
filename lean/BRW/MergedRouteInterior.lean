module

public import BRW.MergedRouteOnce

@[expose] public section

/-! The strict interior estimate in Dec23 §6.1 for every vertex of a
replacement path, including both ends and any intermediate corner. -/

noncomputable section
open LatticeProb
open scoped Classical
namespace BRW.Merged.Route
open Five Simplified

theorem next_between {u v z : Site 5} {i : Fin 5} (h : routedCrossing u v z i ≠ 0)
    (j : Fin 5) :
    u j ≤ (z + unit i) j ∧ (z + unit i) j ≤ v j ∨
    v j ≤ (z + unit i) j ∧ (z + unit i) j ≤ u j := by
  by_cases hj : j = i
  · subst j
    simp only [Pi.add_apply,unit,Pi.single_eq_same]
    unfold routedCrossing at h
    split_ifs at h <;> first | exact (h rfl).elim | omega
  · simpa [unit,Pi.single_eq_of_ne hj] using routedCrossing_between h j

theorem two_ends {u v x z : Site 5} {i : Fin 5} {a : ℝ}
    (h : routedCrossing u v z i ≠ 0) (hu : dist x u ≤ a) (hv : dist x v ≤ a) :
    dist x z ≤ a ∧ dist x (z + unit i) ≤ a := by
  refine ⟨routedCrossing_dist h hu hv,(dist_pi_le_iff (dist_nonneg.trans hu)).mpr fun j ↦ ?_⟩
  have hl := (dist_le_pi_dist x u j).trans hu
  have hr := (dist_le_pi_dist x v j).trans hv
  have he := next_between h j
  simp only [Int.dist_eq',Int.cast_abs,Int.cast_sub,abs_le] at hl hr ⊢
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  all_goals
    have := Int.cast_le (R := ℝ) |>.mpr h₁
    have := Int.cast_le (R := ℝ) |>.mpr h₂
    constructor <;> linarith

variable [shiftPower : ShiftExponent] (D : Observations 5)
  {Z : Fin 5 → ℝ} (hZ : ∀ i, Z i ∈ Set.Ico 0 1)
  {x y : Site 5} (hxy : dist x y ≤ 1)

include hZ hxy in
theorem nonzero_height (h : shiftedSite D Z x ≠ x ∨ shiftedSite D Z y ≠ y) :
    4 ≤ shiftHeight D x := by
  by_contra! hlt
  have hy := height_le_add_one D (x := y) (y := x) (by rwa [dist_comm])
  exact h.elim (fun hx ↦ hx (shiftedSite_of_height_le_four D hZ x hlt.le))
    (fun hn ↦ hn (shiftedSite_of_height_le_four D hZ y (by omega)))

include hZ hxy in
theorem all_inside (h : shiftedSite D Z x ≠ x ∨ shiftedSite D Z y ≠ y)
    {n : ℕ} {w : ℕ → Site 5} (h₀ : w 0 = shiftedSite D Z x)
    (hs : ∀ k < n, Uses (displacedStep D Z x y) (w k) (w (k+1))) :
    let a := 1 + ((shiftHeight D x : ℝ) + 1)/4
    a < shiftHeight D x ∧ ∀ k ≤ n, dist x (w k) ≤ a ∧ w k ∉ missingEndpoints D := by
  let a := 1 + ((shiftHeight D x : ℝ)+1)/4
  have hx : (4:ℝ) ≤ shiftHeight D x := by exact_mod_cast nonzero_height D hZ hxy h
  have hy : (shiftHeight D y : ℝ) ≤ (shiftHeight D x : ℝ)+1 := by
    exact_mod_cast height_le_add_one D (x := y) (y := x) (by rwa [dist_comm])
  have ha : a < shiftHeight D x := by unfold a; linarith
  have hu : dist x (shiftedSite D Z x) ≤ a := by
    rw [dist_comm]; unfold a; linarith [dist_shiftedSite_le D hZ x]
  have hv : dist x (shiftedSite D Z y) ≤ a := by
    have hd := dist_shiftedSite_le D hZ y
    rw [dist_comm] at hd
    unfold a
    linarith [dist_triangle x y (shiftedSite D Z y)]
  refine ⟨ha,fun k hk ↦ ?_⟩
  have hw : dist x (w k) ≤ a := by
    cases k with
    | zero => rwa [h₀]
    | succ k =>
      obtain ⟨z,i,hz,he⟩ := hs k hk
      have hf : dist x z ≤ a ∧ dist x (z+unit i) ≤ a := by
        unfold displacedStep at hz
        split at hz
        · exact two_ends hz hu hv
        · exact two_ends (neg_ne_zero.mp hz) hv hu
      exact he.elim (fun h ↦ h.2.symm ▸ hf.2) (fun h ↦ h.1.symm ▸ hf.1)
  exact ⟨hw,fun ⟨y,hy,hn⟩ ↦ hn (present_inside_height D (hw.trans_lt ha) hy)⟩

end BRW.Merged.Route
