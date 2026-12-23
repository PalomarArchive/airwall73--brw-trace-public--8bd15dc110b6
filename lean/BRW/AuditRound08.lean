module

public import BRW.ProofCuttingIdentityFinal
public import BRW.ObservationTransferFive
import all BRW.ObservationTransferFive
import all BRW.ProofCuttingIdentity

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Cut
open scoped Classical ENNReal BigOperators

#print axioms BRW.Cut.marked_cut
#print axioms BRW.Cut.cuttingIdentity_visits
#print axioms BRW.Cut.cuttingIdentity_proved

#print axioms BRW.Cut.conditionedLaw_available_pair
#print axioms BRW.Cut.measurable_markedScoreByPrefix
#print axioms BRW.Cut.aemeasurable_visitForestValue
-- Check the public types without any finiteness or support condition on Φ.
example (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p 5) = cutFactor p *
      ∫⁻ t, atStarts p (Ord.radiusNat t) (fun x ω ↦
        markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω)))
        ∂ordinarySpatialLaw p :=
  marked_cut p Φ hΦ

example (p : CriticalOffspring) : VisitCutIdentity p := cuttingIdentity_visits p

noncomputable section
namespace Round08

/-- In order, the spine integral, marked right side and visit-averaged right side.
Both right sides include the full factor 10/p₀². -/
def masses (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ :=
  (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p 5,
   cutFactor p * ∫⁻ t, atStarts p (Ord.radiusNat t) (fun x ω ↦
      markedScore t Φ hΦ (rootAt (eternalTree x ω) (originVertex x ω))) ∂ordinarySpatialLaw p,
   cutFactor p * ∫⁻ t, visitForestValue p Φ t ∂ordinarySpatialLaw p)

private theorem masses_eq (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ)
    {a : ℝ≥0∞} (h : (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p 5) = a) :
    masses p Φ hΦ = (a, a, a) := by
  rw [masses, ← marked_cut p Φ hΦ, ← cuttingIdentity_visits p Φ hΦ, h]
  exact Prod.ext rfl (Prod.ext h h)

theorem const_measurable (a : ℝ≥0∞) : measurableTest (fun _ ↦ a) := measurable_const

/-- This computation only uses the probability laws and the definition
of kestenValue. Even the bounded constant 1 counts infinitely many edges. -/
theorem constant_spine (p : CriticalOffspring) (a : ℝ≥0∞) :
    (∫⁻ ω, kestenValue (fun _ ↦ a) ω ∂spatialLaw p 5) = ∑' _n : ℕ, a := by
  have h : kestenValue (fun _ ↦ a) =ᵐ[spatialLaw p 5] fun _ ↦ ∑' _n : ℕ, a := by
    filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
    dsimp only [kestenValue]
    split
    · simp
    · rename_i hn
      exact (hn hf).elim
  rw [lintegral_congr_ae h]
  simp

theorem one_test (p : CriticalOffspring) :
    masses p (fun _ ↦ 1) (const_measurable 1) = (⊤, ⊤, ⊤) := by
  apply masses_eq
  rw [constant_spine]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem zero_test (p : CriticalOffspring) :
    masses p (fun _ ↦ 0) (const_measurable 0) = (0, 0, 0) := by
  apply masses_eq
  rw [constant_spine, tsum_zero]

theorem finite_constant_iff (p : CriticalOffspring) (a : ℝ≥0∞) :
    (∫⁻ ω, kestenValue (fun _ ↦ a) ω ∂spatialLaw p 5) < ⊤ ↔ a = 0 := by
  rw [constant_spine]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ENNReal.tsum_const_eq_top_of_ne_zero ha, ha]

#check const_measurable
#check one_test
#check zero_test
#check finite_constant_iff
#print axioms one_test
#print axioms zero_test
#print axioms finite_constant_iff

-- This test counts only the first spine edge, since the names are a.s. injective.
open private measurable_rootHit from BRW.ObservationTransferFive in
theorem rootHit_measurable : measurableTest rootHit := measurable_rootHit

open private kestenValue_rootHit from BRW.ObservationTransferFive in
theorem rootHit_test (p : CriticalOffspring) :
    masses p rootHit rootHit_measurable = (1, 1, 1) := by
  apply masses_eq
  have hu : onObservation Set.univ rootHit = rootHit := by
    funext t
    simp [onObservation]
  have h : kestenValue rootHit =ᵐ[spatialLaw p 5] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
    simpa [hu] using kestenValue_rootHit ω hf MeasurableSet.univ
  rw [lintegral_congr_ae h]
  simp

-- A degree-zero root gives radius zero and no nonroot leaf to distinguish.
open private leaf_prefix_eq from BRW.ProofCuttingIdentity in
theorem root_only (p : CriticalOffspring) (t : OrdinarySample) (ht : t.1 [] = 0)
    (Φ : TestInput → ℝ≥0∞) (hΦ : measurableTest Φ) :
    Ord.radiusNat t = 0 ∧ (∀ q, markedScore t Φ hΦ q = 0) ∧ visitForestValue p Φ t = 0 := by
  have he {w} (hw : w ∈ ordinaryTree t.1) : w = [] :=
    leaf_prefix_eq ht hw List.nil_prefix
  have hf : (ordinaryTree t.1 : Set (List ℕ)).Finite :=
    (Set.finite_singleton []).subset fun _ hw ↦ he hw
  have hz (q) : markedScore t Φ hΦ q = 0 := by
    rw [markedScore, ENNReal.tsum_eq_zero]
    intro w
    exact (w.property.1 (he w.property.2.1)).elim
  refine ⟨?_, hz, ?_⟩
  · suffices h : (Ord.radiusNat t : ℝ≥0∞) = 0 by exact_mod_cast h
    rw [Ord.radiusNat_spec_of_finite _ hf, Ord.radius]
    refine le_antisymm (iSup_le fun w ↦ ?_) bot_le
    by_cases hw : w ∈ ordinaryTree t.1
    · rw [ite_eq_left hw, he hw]
      simp
    · rw [ite_eq_right hw]
  · rw [← marked_atStarts_eq_visitForestValue p t hf hΦ]
    simp [atStarts, hz]

#check rootHit_test
#check root_only
#print axioms rootHit_test
#print axioms root_only

end Round08
