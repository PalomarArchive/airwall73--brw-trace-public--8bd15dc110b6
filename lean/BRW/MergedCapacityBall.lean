module

public import BRW.MergedCapacity
public import BRW.MergedCubeBounds

@[expose] public section

/-! Growth of branching capacity for closed balls in the lattice maximum
norm. The constants depend only on dimension and offspring law. -/

noncomputable section
open LatticeProb Filter MeasureTheory
open scoped Topology ENNReal

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d] (p : CriticalOffspring)

omit [NeZero d] in
theorem shifted_ball {r : ℝ} (hr : 0 ≤ r) (y z : Site d) :
    visitsSet (latticeCube y r) z = Walk.reachesCube (z-y) r := by
  have he (δ : StepField d) (w : List ℕ) :
      position (z-y) δ w = position z δ w - y := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w j ih => rw [position_child,position_child,ih]; abel
  have ha (δ : StepField d) (w : List ℕ) : position z δ w ∈ latticeCube y r ↔
      dist (position (z-y) δ w) 0 ≤ r := by
    rw [mem_latticeCube_iff_dist_le _ _ hr,dist_comm y,← dist_sub_right _ y y,sub_self,he]
  simp only [visitsSet,Walk.reachesCube,ha]

theorem ball_capacity (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (y : Site d) (r : ℝ), 1 ≤ r →
      c*r^(d-4) ≤ branchingCapacity (latticeCube y r) p ∧
      branchingCapacity (latticeCube y r) p ≤ C*r^(d-4) := by
  obtain ⟨c,C,hc,hC,h⟩ := Region.distant_cube (d := d) p hd
  refine ⟨c,C,hc,hC,fun y r hr ↦ ?_⟩
  let Q := latticeCube y r
  have hb : ∀ᶠ z in far d, c*r^(d-4) ≤ hit Q p z / g z y ∧
      hit Q p z / g z y ≤ C*r^(d-4) := by
    filter_upwards [beyond (2*r+dist y 0)] with z hz
    have hz' : 2*r < dist (z-y) 0 := by
      have ht := dist_triangle z y 0
      rw [← dist_sub_right z y y,sub_self] at ht
      linarith
    obtain ⟨hl,hu⟩ := h r hr (z-y) hz'
    have hf := ENNReal.toReal_mono (measure_ne_top _ _) hl
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (g_finite hd 0 (z-y))) hu
    have he : (srwGreen 0 (z-y)).toReal = g z y := by
      change g 0 (z-y) = _
      rw [g_symm,g_real hd,g_real hd,sub_zero]
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),he] at hf ht
    rw [hit,hitE,shifted_ball (by linarith),le_div_iff₀ (g_pos hd z y),
      div_le_iff₀ (g_pos hd z y)]
    exact ⟨hf,ht⟩
  have ht := center Q p hd y
  exact ⟨ge_of_tendsto ht (hb.mono fun _ hh ↦ hh.1),
    le_of_tendsto ht (hb.mono fun _ hh ↦ hh.2)⟩

end BRW.Merged.Capacity
