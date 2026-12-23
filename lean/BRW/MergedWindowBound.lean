module

public import BRW.MergedPortKappa
public import BRW.MergedWindowTest
public import BRW.MergedAnnularWeight

@[expose] public section

/-! The number of eligible cuts is bounded even by the number of
*spine* visits to the closed box, which has finite second moment. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut BRW.Merged.Star Annular
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}
  {Q : Region} {t : ℝ} {C : ℝ≥0∞} {Φ : TestInput → ℝ≥0∞}
  (h : WindowTest Q t C Φ)

include h

theorem WindowTest.total (ω : SpatialSample starDim) (n : ℕ) :
    vacantRaySum ω n Φ ≤ C * visits (latticeCube 0 t) ω := by
  unfold vacantRaySum
  split
  · rename_i hf
    let B := latticeCube (0 : Site starDim) t
    let I (j : ℕ) := (B : Set (Site starDim)).indicator (1 : Site starDim → ℝ≥0∞)
      (spatialSpine 0 ω j)
    have he : (∫⁻ _Y, C * visits B ω ∂(G ω n).law hf) = C * visits B ω := by simp
    refine le_trans ?_ he.le
    apply lintegral_mono_ae
    filter_upwards [native_kappa (ω := ω) (n := n) hf] with X hk
    calc
      _ ≤ ∑ i : Fin n, C * I i.val := by
        apply sum_le_sum
        intro i _
        by_cases hm : spatialSpine 0 ω i ∈ B
        · simp only [I,Set.indicator_of_mem (show spatialSpine 0 ω i ∈ (B : Set _) from hm),
            Pi.one_apply,mul_one]
          exact h.bound _ _ _ (hk i)
        · have hd : t < dist (spatialSpine 0 ω i) 0 := by
            rw [dist_comm]
            exact lt_of_not_ge fun hh ↦ hm ((mem_latticeCube_iff_dist_le _ _ h.ht).mpr hh)
          have hg : beyond (vacantRayTest ω n i X).observations
              (vacantRayTest ω n i X).rootSide t :=
            Or.inl ⟨_,⟨vacantSpineStar ω n i i.isLt.le,rfl⟩,parent_in X i,hd⟩
          exact le_of_eq_of_le (h.off _ _ _ hg) bot_le
      _ = C * ∑ j ∈ range n, I j := by rw [← mul_sum,Fin.sum_univ_eq_sum_range I]
      _ ≤ C * visits B ω := mul_le_mul_right (ENNReal.sum_le_tsum _) _
  · exact bot_le

theorem WindowTest.square (p : CriticalOffspring) :
    (∫⁻ ω, (C * visits (latticeCube (0 : Site starDim) t) ω)^2 ∂spatialLaw p starDim) ≠ ⊤ := by
  simp_rw [mul_pow]
  rw [lintegral_const_mul _ ((measurable_visits _).pow_const _)]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top h.finite)
    (visits_square_finite p (le_trans (by decide : 3 ≤ 5) starDim_gt) _).ne

end BRW.Merged.Ports
