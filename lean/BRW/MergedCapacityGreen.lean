module

public import BRW.MergedGreen
public import BRW.MergedSetPotential
public import LatticeProb.Walk.SimpleRandomWalkKernels.GRGrad
import all BRW.OrdinaryPoint

@[expose] public section

/-! Green estimates for the finite-set comparison at lines 1052–1059.
Real-valued kernels are used when the charge can have either sign. -/

noncomputable section
open LatticeProb Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Capacity
open private green_real green_symm from BRW.OrdinaryPoint

def far (d : ℕ) : Filter (Site d) := comap (fun z ↦ dist z 0) atTop

variable {d : ℕ}

theorem far_dist : Tendsto (fun z : Site d ↦ dist z 0) (far d) atTop :=
  tendsto_comap

theorem beyond (r : ℝ) : ∀ᶠ z : Site d in far d, r < dist z 0 :=
  far_dist.eventually (eventually_gt_atTop _)

variable [NeZero d]

instance far_neBot : (far d).NeBot := by
  let z (n : ℕ) : Site d := fun _ ↦ n
  have h : Tendsto z atTop (far d) := by
    rw [far,tendsto_comap_iff]
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    simp [z,Int.dist_eq']
  exact h.neBot

def g (x y : Site d) := (srwGreen x y).toReal

theorem g_nonneg (x y : Site d) : 0 ≤ g x y := ENNReal.toReal_nonneg

theorem g_finite (hd : 5 ≤ d) (x y : Site d) : srwGreen x y ≠ ∞ := by
  rw [green_real (by omega)]
  exact ENNReal.ofReal_ne_top

theorem g_real (hd : 5 ≤ d) (x y : Site d) :
    g x y = srwGreenInf d (x-y) := by
  rw [g,green_real (by omega),srwGreenInf,ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ srwHeat_nonneg _ _)]

theorem g_symm (x y : Site d) : g x y = g y x :=
  congrArg ENNReal.toReal (green_symm x y)

theorem g_compare (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Site d,
      c/(1+dist x y)^(d-2) ≤ g x y ∧ g x y ≤ C/(1+dist x y)^(d-2) := by
  obtain ⟨c,C,hc,hC,h⟩ := green_two_sided hd
  refine ⟨c,C,hc,hC,fun x y ↦ ?_⟩
  have hl := ENNReal.toReal_mono (g_finite hd x y) (h x y).1
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x y).2
  rw [ENNReal.toReal_ofReal (by positivity)] at hl hu
  exact ⟨hl,hu⟩

theorem g_pos (hd : 5 ≤ d) (x y : Site d) : 0 < g x y := by
  obtain ⟨c,C,hc,hC,h⟩ := g_compare (d := d) hd
  exact lt_of_lt_of_le (by positivity) (h x y).1

theorem three (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y u : Site d,
      g x u * g u y ≤ C * g x y * (g x u + g y u) := by
  obtain ⟨C,hC,hf,h⟩ := Region.three_green (d := d) hd
  refine ⟨C.toReal,ENNReal.toReal_pos hC.ne' hf.ne,fun x y u ↦ ?_⟩
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.ne (g_finite hd x y))
    (ENNReal.add_ne_top.mpr ⟨g_finite hd x u,g_finite hd y u⟩)
  simpa only [g,ENNReal.toReal_mul,ENNReal.toReal_add (g_finite hd x u) (g_finite hd y u)]
    using ENNReal.toReal_mono hfin (h x y u)

end BRW.Merged.Capacity
