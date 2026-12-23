module

public import BRW.MergedThinTrace

@[expose] public section

/-! Quadratic volume growth along a subsequence rules out transience. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal Topology

namespace BRW.Merged.Thin
variable (ω : SpatialSample 5)

def scaled (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((sites ω n).card / (n : ℝ)^2)

theorem ramp_test (K : TraceEdge ω → ℝ) (hu : (traceNet ω).UnitFlow (traceRoot 0 ω) K)
    (n : ℕ) :
    (n : ℝ)^2 ≤ 5 * (sites ω n).card * ∑' e, active ω K n e ^ 2 := by
  let G := traceNet ω
  let f := ramp ω n
  let S := band ω n
  have he : (∑ e ∈ S, G.grad f e * active ω K n e) = n := by
    have ho : traceRoot 0 ω ∈ inside ω n := by
      rw [mem_inside]
      change dist (0 : Site 5) 0 ≤ _
      rw [dist_self]; positivity
    have hv : f (traceRoot 0 ω) = n := on_ramp ω n _ (by simp [traceRoot])
    calc
      _ = ∑ e ∈ S, G.grad f e * K e := by
        apply sum_congr rfl
        intro e _
        unfold active
        split
        · rename_i h
          change G.grad f e = 0 at h
          rw [h,zero_mul,zero_mul]
        · rfl
      _ = ∑ v ∈ inside ω n, f v * G.div K v := G.sum_by_parts f _ (off_ramp ω n) K
      _ = _ := by
        change G.UnitFlow (traceRoot 0 ω) K at hu
        unfold Network.UnitFlow at hu
        simp [hu,mul_ite,ho,hv]
  have hcs := G.weighted_cs S (G.grad f) (active ω K n)
  rw [he] at hcs
  have hc : (∑ e ∈ S, G.c e * G.grad f e ^ 2) ≤ 5 * ((sites ω n).card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ S, (1:ℝ) := by
        refine sum_le_sum fun e _ ↦ ?_
        change 1 * _ ≤ _
        rw [one_mul]
        exact ramp_grad ω n e
      _ = (S.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast band_card ω n
  have hz (e : TraceEdge ω) (he : e ∉ S) : active ω K n e ^ 2 = 0 := by
    have hg := G.grad_zero f (off_ramp ω n) he
    simp [active,show (traceNet ω).grad (ramp ω n) e = 0 from hg]
  have hs : (∑ e ∈ S, active ω K n e ^ 2 / G.c e) = ∑' e, active ω K n e ^ 2 := by
    rw [tsum_eq_sum hz]
    exact sum_congr rfl fun e _ ↦ div_one _
  rw [hs] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hc (tsum_nonneg fun _ ↦ sq_nonneg _))

theorem transient_growth (ht : firstReturn ω < 1) :
    Tendsto (scaled ω) atTop (𝓝 ⊤) := by
  obtain ⟨K,hu,hf⟩ := (firstReturn_lt_iff ω).mp ht
  apply ENNReal.tendsto_ofReal_atTop.comp
  apply tendsto_atTop.2
  intro a
  let b := max a 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [(vanishing ω K hf).eventually (gt_mem_nhds (by positivity : 0 < 1/(5*b))),
    eventually_gt_atTop (0:ℕ)] with n h hpos
  have hn : 0 < (n : ℝ)^2 := by positivity
  have ht' := (ramp_test ω K hu n).trans (mul_le_mul_of_nonneg_left h.le (by positivity))
  change a ≤ (sites ω n).card / (n : ℝ)^2
  apply (le_max_left a 1).trans
  rw [le_div_iff₀ hn]
  have := (le_div_iff₀ (by positivity : 0 < 5*b)).mp
    (show (n : ℝ)^2 ≤ 5 * (sites ω n).card * 1 / (5*b) by rw [mul_div_assoc]; exact ht')
  nlinarith only [this]

theorem recurrent_of_liminf (h : liminf (scaled ω) atTop < ⊤) : firstReturn ω = 1 := by
  refine le_antisymm (prob_le_one) (le_of_not_gt fun ht ↦ ?_)
  exact h.ne (transient_growth ω ht).liminf_eq

end BRW.Merged.Thin
