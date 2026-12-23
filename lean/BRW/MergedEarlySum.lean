module

public import BRW.MergedEarlyCharts

@[expose] public section

/-! A version of the actual finite endpoint sum on the *original*
infinite sample, measurable before the future spine steps are taken.
The choice of edge is made after sampling one native configuration. -/

noncomputable section
open LatticeProb MeasureTheory Filter Finset
open scoped Classical ENNReal

namespace BRW.Merged.Annular
open Simplified Cut
variable [ambientStar : StarDimension]

abbrev Chart := SpatialCutPrefix × SpatialCutPrefix

def chartValue (Φ : TestInput → ℝ≥0∞) (q : Chart) :=
  let z := position q.1.arrivalSite q.2.directions q.2.1.exitWord.dropLast
  let h := (reversed_facing_iff z q.1 q.2).mpr rfl
  ∫⁻ X, Φ (pooledTest h X) ∂joinedPairLaw h

def term (n : ℕ) (Φ : TestInput → ℝ≥0∞) (i : Fin n) (q : Chart)
    (ω : SpatialSample starDim) :=
  if endpointDepth q.1 q.2 = n ∧ q.1.1.exitWord.length = i.val+1 then
    (jointCut q.1 q.2).indicator (fun _ ↦ chartValue Φ q) ω else 0

def earlySum (Φ : TestInput → ℝ≥0∞) (n : ℕ) (ω : SpatialSample starDim) :=
  ∑ i : Fin n, ∑' q, term n Φ i q ω

theorem earlySum_early (Φ : TestInput → ℝ≥0∞) (n : ℕ) :
    Early (n+1) (earlySum Φ n) := by
  constructor
  · apply Finset.measurable_sum
    intro i _
    apply Measurable.tsum
    intro q
    unfold term
    by_cases h : endpointDepth q.1 q.2 = n ∧ q.1.1.exitWord.length = i.val+1
    · simp only [ite_eq_left h]
      exact measurable_const.indicator (measurableSet_jointCut ..)
    · simp only [ite_eq_right h]
      exact measurable_const
  · intro g
    letI : MeasurableSpace (StepField starDim) := sectionSpace g (n+1)
    apply Finset.measurable_sum
    intro i _
    apply Measurable.tsum
    intro q
    unfold term
    by_cases h : endpointDepth q.1 q.2 = n ∧ q.1.1.exitWord.length = i.val+1
    · simp only [ite_eq_left h]
      have hs := chart_section q.1 q.2 g
      rw [h.1] at hs
      simp only [Set.indicator_apply]
      exact Measurable.ite hs measurable_const measurable_const
    · simp only [ite_eq_right h]
      exact measurable_const

theorem earlySum_eq (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    ∀ᵐ ω ∂spatialLaw p starDim, ∀ n : ℕ, earlySum Φ (n+1) ω = vacantRaySum ω (n+1) Φ := by
  filter_upwards [jointCut_partition p] with ω part n
  have hf : (vacantNetwork ω (n+1)).vertices.Finite := by
    obtain ⟨q,⟨h,hq,_⟩,_⟩ := jointCut_edges part n ⟨0,Nat.succ_pos _⟩
    rw [← h]
    exact vacantNetwork_finite hq
  have h (i : Fin (n+1)) :
      Measurable (fun X ↦ Φ (vacantRayTest ω (n+1) i X)) ∧
      (∑' q, term (n+1) Φ i q ω) =
        ∫⁻ X, Φ (vacantRayTest ω (n+1) i X) ∂(vacantNetwork ω _).law hf := by
    obtain ⟨q,⟨hn,hq,hi⟩,hu⟩ := jointCut_edges part n i
    let z := position q.1.arrivalSite q.2.directions q.2.1.exitWord.dropLast
    obtain ⟨hm,he⟩ := native_test_integral (z := z) hq rfl hn i hi Φ hΦ
    refine ⟨hm,?_⟩
    rw [tsum_eq_single q]
    · rw [term,ite_eq_left ⟨hn,hi⟩,Set.indicator_of_mem hq]
      exact (he hf).symm
    · intro a ha
      unfold term
      split
      · rename_i hs
        exact Set.indicator_of_notMem (fun hw ↦ ha (hu a ⟨hs.1,hw,hs.2⟩)) _
      · rfl
  rw [vacantRaySum,dite_eq_left hf,lintegral_finsetSum _ fun i _ ↦ (h i).1]
  exact sum_congr rfl fun i _ ↦ (h i).2

end BRW.Merged.Annular
