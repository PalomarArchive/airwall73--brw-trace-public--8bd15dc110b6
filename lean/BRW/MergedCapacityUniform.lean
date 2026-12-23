module

public import BRW.MergedExteriorComparison

@[expose] public section

/-! Uniform finite-set estimates. A radius enclosing the target is the
only information about its shape needed in the separation condition.
Here and throughout, balls use the paper's maximum norm. -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical Topology
namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d] (Q : Finset (Site d)) (p : CriticalOffspring)

omit [NeZero d] in
theorem translated_visits (y z : Site d) :
    visitsSet (Q.image (· - y)) (z-y) = visitsSet Q z := by
  have he (δ : StepField d) (w : List ℕ) : position (z-y) δ w = position z δ w - y := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w j ih => rw [position_child,position_child,ih]; abel
  ext t
  simp [visitsSet,he]

theorem translate_green (hd : 5 ≤ d) (z y : Site d) : g (z-y) 0 = g z y := by
  rw [g_real hd,g_real hd,sub_zero]

theorem translate_capacity (hd : 5 ≤ d) (y : Site d) :
    branchingCapacity (Q.image (· - y)) p = branchingCapacity Q p := by
  have ht : Tendsto (fun z : Site d ↦ z-y) (far d) (far d) := by
    rw [far,tendsto_comap_iff]
    refine tendsto_atTop.2 fun a ↦ ?_
    filter_upwards [beyond (a+dist y 0)] with z hz
    change a ≤ dist (z-y) 0
    have h := dist_triangle z y 0
    rw [← dist_sub_right z y y,sub_self] at h
    linarith
  have h := (capacity_limit (Q.image (· - y)) p hd).comp ht
  simp only [Function.comp_def,hit,hitE,translated_visits,translate_green hd] at h
  exact tendsto_nhds_unique h (center Q p hd y)

theorem uniform_finite (hd : 5 ≤ d) (p : CriticalOffspring) :
    ∃ L c C : ℝ, 1 ≤ L ∧ 0 < c ∧ 0 < C ∧
    ∀ (y : Site d) (r : ℝ), 1 ≤ r → ∀ Q : Finset (Site d), Q ⊆ latticeCube y r →
      ∀ z : Site d, L*r ≤ dist z y →
        c * branchingCapacity Q p * g z y ≤ hit Q p z ∧
        hit Q p z ≤ C * branchingCapacity Q p * g z y := by
  obtain ⟨L,c,C,hL,hc,hC,h⟩ := Exterior.compare (d := d) hd p
  refine ⟨L,c,C,hL,hc,hC,fun y r hr A hA z hz ↦ ?_⟩
  have he (x : Site d) : dist (x-y) 0 = dist x y := by
    rw [← dist_sub_right x y y,sub_self]
  have hr' := zero_le_one.trans hr
  have hQ : A.image (· - y) ⊆ latticeCube 0 r := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [mem_latticeCube_iff_dist_le _ _ hr',dist_comm,he,dist_comm]
    exact (mem_latticeCube_iff_dist_le _ _ hr').mp (hA hx)
  have hl := h r hr _ hQ (z-y) (hz.trans_eq (he z).symm)
  simpa only [translate_capacity A p hd y,translate_green hd,
    hit,hitE,translated_visits] using hl

end BRW.Merged.Capacity
