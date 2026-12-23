module

public import BRW.MergedLowField
public import BRW.MergedHeatTail

@[expose] public section

/-! Uniform tightness at diffusive distance along the ray. -/

noncomputable section
open MeasureTheory LatticeProb Filter
open scoped ENNReal Topology

namespace BRW.Merged.Low

variable {d : ℕ} [NeZero d]

def farAt (K i : ℕ) := {r : Rays d | Real.sqrt (↑(K*(i+1)) : ℝ) < dist (path r i) 0}

theorem path_tail (p : CriticalOffspring) (K i : ℕ) :
    rayLaw d (farAt K i) ≤ ENNReal.ofReal (2*d*Real.exp (-(K:ℝ)/2)) := by
  by_cases hi : i = 0
  · simp [farAt,hi,path,not_lt.mpr (Real.sqrt_nonneg _)]
  let a := Real.sqrt (↑(K*(i+1)) : ℝ)
  have hu : farAt (d := d) K i ⊆ ⋃ z : Site d, {r | path r i = z ∧ a < dist 0 z} :=
    fun r hr ↦ Set.mem_iUnion.mpr ⟨path r i,rfl,by rwa [dist_comm]⟩
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans (le_trans ?_
    ((Heat.walk_tail i (by omega) (0 : Site d) ha).trans ?_)))
  · refine ENNReal.tsum_le_tsum fun z ↦ ?_
    by_cases hz : a < dist 0 z
    · simpa only [hz,and_true,Heat.outside,ite_eq_left hz.le] using (ray_marginal p i z).le
    simp only [hz]
    simp
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold a
    rw [Real.exp_le_exp,Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hi' : 0 < (i:ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0:ℝ) ≤ K by positivity]

theorem tight_path (p : CriticalOffspring) (L : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℕ, L ≤ K ∧ ∀ i, rayLaw d (farAt K i) ≤ ε := by
  have ht : Tendsto (fun K : ℕ ↦ -(K:ℝ)/2) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have he : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (2*d*Real.exp (-(K:ℝ)/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.tendsto_exp_atBot.comp ht).const_mul (2*d:ℝ))
  obtain ⟨K,hk,hu⟩ := ((eventually_ge_atTop L).and (he.eventually (Iio_mem_nhds hε))).exists
  exact ⟨K,hk,fun i ↦ (path_tail p K i).trans (le_of_lt hu)⟩

end BRW.Merged.Low
