module

public import BRW.MainRefFree
import all BRW.ProofOutsideEstimate
import all BRW.MainRefFree
import all BRW.ObservedGeometryFive

@[expose] public section

/-! Statements of Proposition 4.2 and Corollary 4.3 of the simplified paper.
These proofs transfer the visit-cut estimates. The finite-spine counting
identity of §4.2 is a separate assertion. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal Classical

namespace BRW.Simplified
open Cut Five

/-- A root-side star, or an endpoint of a terminal carried by such a star,
lies strictly outside the closed cube of radius `s`. -/
def cutBeyond (s : ℝ) (t : TestInput) : Prop :=
  (∃ v ∈ t.observations.stars, v.1 ∈ t.rootSide ∧ s < dist v.2 0) ∨
    ∃ u ∈ t.observations.terminals, u.carrier ∈ t.rootSide ∧
      (s < dist u.site 0 ∨ s < dist u.toward 0)

/-- The reciprocal conductance counted once for each cut with R(A) > s. -/
def strictCutInverse (s : ℝ) (t : TestInput) : ℝ≥0∞ :=
  if cutBeyond s t then inverseBoundary t else 0

open BRW.Cut (reaches farInverse)
open private lintegral_farInverse_of_visit_bounds measurable_farInverse from BRW.ProofOutsideEstimate

/-- Proposition 4.2, including the strict radius test on the original random
spine. This derivation uses the visit identity for the non-strict majorant. -/
theorem starCut_of_visits (p : CriticalOffspring) :
    (∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
      (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p 5) =
        ∫⁻ ω, kestenValue (paperAverage Φ) ω ∂spatialLaw p 5) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ ω, kestenValue (strictCutInverse s) ω ∂spatialLaw p 5) ≤ ENNReal.ofReal (C / (1+s)) := by
  refine ⟨fun _ ↦ exchange_visits p, ?_⟩
  obtain ⟨C, hC, hbound⟩ := lintegral_farInverse_of_visit_bounds
    (ordinaryRadiusTail_reffree p) (reciprocal_visits_bound p)
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have htest (t : TestInput) : strictCutInverse s t ≤ farInverse s t := by
    by_cases h : cutBeyond s t
    · have hr : reaches t.observations t.rootSide s := by
        rcases h with ⟨v, hv, ha, hl⟩ | ⟨u, hu, ha, hl⟩
        · exact Or.inr (Or.inl ⟨v, hv, ha, hl.le⟩)
        · exact Or.inr (Or.inr ⟨u, hu, ha, hl.imp le_of_lt le_of_lt⟩)
      simp [strictCutInverse, farInverse, h, hr]
    · simp [strictCutInverse, h]
  calc
    _ ≤ ∫⁻ ω, kestenValue (farInverse s) ω ∂spatialLaw p 5 := by
      apply lintegral_mono
      intro ω
      dsimp only [kestenValue]
      split_ifs
      · exact lintegral_mono fun _ ↦ ENNReal.tsum_le_tsum fun _ ↦ htest _
      · rfl
    _ = _ := cuttingIdentity_visits p _ (measurable_farInverse s)
    _ ≤ _ := hbound s hs

/-- The larger of the two endpoint norms, as in §4.3. -/
def maxRadius (b : Bond) : ℝ :=
  max (dist (bondEnds b).1 0) (dist (bondEnds b).2 0)

/-- A nearest-neighbour step can change the radial cutoff by at most one. -/
theorem maxRadius_le_rho_add_one (b : Bond)
    (h : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) : maxRadius b ≤ rho b + 1 := by
  let x := (bondEnds b).1
  let y := (bondEnds b).2
  have hxy := dist_triangle x y 0
  have hyx := dist_triangle y x 0
  rw [dist_comm y x] at hyx
  change dist x y ≤ 1 at h
  change max (dist x 0) (dist y 0) ≤ min (dist x 0) (dist y 0) + 1
  rcases le_total (dist x 0) (dist y 0) with hl | hl
  · rw [max_eq_right hl, min_eq_left hl]; linarith
  · rw [max_eq_left hl, min_eq_right hl]; linarith

/-- Candidate energy outside the maximum-endpoint cutoff, before projection. -/
def maxOutsideEnergy (D : Observations 5) (J : Candidate D → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑' e : Candidate D, if s < maxRadius (project e) then
    ENNReal.ofReal (J e ^ 2 / conductance D e) else 0

open BRW.Five (edgeEnergy)

/-- Comparison of the two tails, including edges meeting a boundary face. -/
theorem maxOutsideEnergy_le_shift (D : Observations 5) (J : Candidate D → ℝ) (s : ℝ)
    (h : ∀ e : Candidate D, dist (bondEnds (project e)).1 (bondEnds (project e)).2 ≤ 1) :
    maxOutsideEnergy D J s ≤ outsideEnergy D J (s-1) := by
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases he : s < maxRadius (project e)
  · have hl := maxRadius_le_rho_add_one _ (h e)
    simp [he, show s-1 < rho (project e) by linarith, edgeEnergy]
  · simp [he]

open private projected_adj_ae from BRW.MainRefFree
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- Corollary 4.3 for the observed signed current, including 0 ≤ s < 1.
For these radii the full integrable candidate energy bounds the core. -/
theorem maxOutsideCurrent_of_visits (p : CriticalOffspring) {K : CutIntensity}
    (hDis : RepresentsCutIntensity p (observationLaw p) K) (hNorm : RootNormalized (observationLaw p) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (C / (1+s)) := by
  obtain ⟨C, hC, htail⟩ := outsideCurrent_reffree p hDis hNorm
  let B := ∫⁻ D, ∑' e : Candidate D, ENNReal.ofReal
    (weight (project e) * current K D e ^ 2 / conductance D e) ∂observationLaw p
  have hB : B < ⊤ := weightedCurrent_mean_lt_top_reffree p hDis hNorm
  refine ⟨2 * (C + B.toReal), by positivity, fun s hs ↦ ?_⟩
  rcases le_total 1 s with h | h
  · calc
      _ ≤ ∫⁻ D, outsideEnergy D (current K D) (s-1) ∂observationLaw p := by
        apply lintegral_mono_ae
        filter_upwards [projected_adj_ae hDis hNorm] with D ha
        apply maxOutsideEnergy_le_shift
        intro e
        have he : s((bondEnds (project e)).1, (bondEnds (project e)).2) =
            s(e.val.1.site, e.val.1.toward) := bondEnds_mk (project e)
        rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · exact dist_le_one_of_lattice_adj (ha _ e.property)
        · exact dist_le_one_of_lattice_adj (ha _ e.property).symm
      _ ≤ _ := htail (s-1) (by linarith)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 1+(s-1) = s by ring, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr h), mul_nonneg B.toReal_nonneg hs]
  · calc
      _ ≤ B := by
        apply lintegral_mono
        intro D
        apply ENNReal.tsum_le_tsum
        intro e
        split_ifs
        · apply ENNReal.ofReal_le_ofReal
          apply div_le_div_of_nonneg_right _ (by unfold conductance; positivity)
          have hw : 1 ≤ weight (project e) :=
            Real.one_le_rpow (le_add_of_nonneg_right (le_min dist_nonneg dist_nonneg)) (by norm_num)
          exact le_mul_of_one_le_left (sq_nonneg _) hw
        · exact zero_le
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg B.toReal_nonneg (sub_nonneg.mpr h)]

end BRW.Simplified
