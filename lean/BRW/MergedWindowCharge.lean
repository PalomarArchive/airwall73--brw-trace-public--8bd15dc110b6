module

public import BRW.MergedWindowLimit
public import BRW.MergedAnnulusCost
public import BRW.MergedStarMonotone

@[expose] public section

/-! The radius-window reciprocal test of Proposition 5.4 belongs to
the class of stabilizing observations, with bound one on actual cuts. -/

noncomputable section
open LatticeProb MeasureTheory Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Star
open Cut Ports Simplified

theorem charge_test {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    WindowTest (latticeCube 0 t) t 1 (charge s t) := by
  refine ⟨ht,Finset.Subset.refl _,ENNReal.one_ne_top,measurable_charge hs ht,?_,?_,?_⟩
  · intro D A e h
    simp [charge,kept,h]
  · intro D E A e _ he hc
    have hk : kept D s t A ↔ kept E s t A := and_congr (he s) (not_congr (he t))
    by_cases ha : kept D s t A
    · simp only [charge,ite_eq_left ha,ite_eq_left (hk.mp ha),inverseBoundary,hc.kappa]
    · simp only [charge,ite_eq_right ha,ite_eq_right (hk.not.mp ha)]
  · intro D A e h
    unfold charge
    split
    · exact ENNReal.inv_le_one.mpr h
    · exact bot_le

theorem annular_limit (p : CriticalOffspring) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun R ↦ annular p R (charge s t)) atTop
      (𝓝 (∫⁻ ω, kestenValue (charge s t) ω ∂spatialLaw p 5)) :=
  (charge_test hs ht).limit p

theorem finite_radius_cost (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (∫⁻ ω, kestenValue (charge s t) ω ∂spatialLaw p 5) ≤ ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C,hC,hu⟩ := annular_cost p
  refine ⟨C,hC,fun s t hs ht ↦ le_of_tendsto (annular_limit p hs ht) ?_⟩
  by_cases h : s < t
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (4*(1+t)))] with R hR
    exact hu s t hs h R hR
  · have hz (u : TestInput) : charge s t u = 0 :=
      ite_eq_right (fun h' ↦ h'.2 (beyond_antitone (le_of_not_gt h) h'.1))
    filter_upwards with R
    simp [annular,vacantPathIntegral,vacantRaySum,hz]

end BRW.Merged.Star
