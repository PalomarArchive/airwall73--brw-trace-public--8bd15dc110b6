module

public import BRW.MergedCapacityGreen

@[expose] public section

/-! The convolution bound controlling the moving part in the
finite-set Green ratio. -/

noncomputable section
open LatticeProb Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Capacity
variable {d : ℕ} [NeZero d]

theorem g_square (hd : 5 ≤ d) (x : Site d) :
    Summable (fun u ↦ g x u ^ 2) := by
  obtain ⟨C,_,h⟩ := green_convolution hd
  have hf := ((h x x).2.2.trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [g,ENNReal.toReal_pow] using ENNReal.summable_toReal hf

theorem g_convolution (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Site d,
      Summable (fun u ↦ g x u * g y u) ∧
      (∑' u, g x u * g y u) ≤ C / (1+dist x y)^(d-4) := by
  obtain ⟨C,hC,h⟩ := green_convolution hd
  refine ⟨C,hC,fun x y ↦ ?_⟩
  have hf := ((h x y).2.1.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x y).2.1
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.tsum_toReal_eq
    (fun u ↦ ENNReal.mul_ne_top (g_finite hd x u) (g_finite hd u y))] at hu
  have he (u : Site d) : (srwGreen x u * srwGreen u y).toReal = g x u * g y u := by
    rw [ENNReal.toReal_mul,g_symm y u]
    rfl
  simpa only [he] using And.intro (ENNReal.summable_toReal hf) hu

theorem vanishing (hd : 5 ≤ d) :
    Tendsto (fun z ↦ ∑' u, g z u * g 0 u) (far d) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := g_convolution (d := d) hd
  have ht : Tendsto (fun z : Site d ↦ 1+dist z 0) (far d) atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one) far_dist
  have hd' : d-4 ≠ 0 := by omega
  have ht' := (tendsto_pow_atTop hd').comp ht
  refine squeeze_zero (fun z ↦ tsum_nonneg fun u ↦ mul_nonneg (g_nonneg _ _) (g_nonneg _ _))
    (fun z ↦ (h z 0).2) ?_
  exact tendsto_const_nhds.div_atTop ht'

end BRW.Merged.Capacity
