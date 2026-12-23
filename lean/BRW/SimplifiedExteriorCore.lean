module

public import BRW.SimplifiedStarEstimates
import all BRW.MainRefFree
import all BRW.ObservedGeometryFive

@[expose] public section

/-! The small-radius part of Corollary 4.3 uses a finite set of physical bonds.
Only the unweighted exterior estimate is needed for the other bonds. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified
open Cut Five
open BRW.Five (coreBonds)
open private core_energy_le projected_adj_ae from BRW.MainRefFree
open BRW.Five (edgeEnergy)
open private dist_le_one_of_lattice_adj from BRW.ObservedGeometryFive

/-- The finite deterministic budget for the core bonds of Corollary 4.3. -/
def coreBudget : ℝ≥0∞ := ∑ b ∈ coreBonds, ENNReal.ofReal (weight b * (1/8))

/-- A pointwise bound for any radius using only the single-bond estimate on the
finite core and the unweighted current outside radius one. -/
theorem maxOutsideEnergy_le_core_add (D : Observations 5) (J : Candidate D → ℝ) (s : ℝ)
    (ha : ∀ e ∈ D.pairs, (lattice 5).Adj e.1.site e.1.toward)
    (hb : ∀ (b : Bond) (F : Finset (Candidate D)), (∀ e ∈ F, project e=b) →
      (∑ e ∈ F, J e^2 / conductance D e) ≤ (1:ℝ)/8) :
    maxOutsideEnergy D J s ≤ coreBudget + outsideEnergy D J 1 := by
  apply le_trans _ (add_le_add_left (core_energy_le D J ha hb) (outsideEnergy D J 1))
  rw [outsideEnergy,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro e
  by_cases hs : s < maxRadius (project e)
  · rw [ite_eq_left hs]
    by_cases hr : rho (project e) ≤ 1
    · rw [ite_eq_left hr]
      apply le_add_of_le_left
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by unfold conductance; positivity)
      have hw : 1 ≤ weight (project e) :=
        Real.one_le_rpow (le_add_of_nonneg_right (le_min dist_nonneg dist_nonneg)) (by norm_num)
      exact le_mul_of_one_le_left (sq_nonneg _) hw
    · rw [ite_eq_right hr,ite_eq_left (lt_of_not_ge hr),zero_add]
      rfl
  · rw [ite_eq_right hs]; exact zero_le

/-- Corollary 4.3 with maximum-endpoint radius, obtained from the unweighted
visit-cut exterior estimate and the finite-core bond bound for the actual disintegrated current. -/
theorem maxOutsideCurrent_of_finite_core (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (B/(1+s)) := by
  let _ := observation_probability_of_rootNormalized hK hn
  obtain ⟨C,hC,htail⟩ := outsideCurrent_reffree p hK hn
  let A := coreBudget+ENNReal.ofReal (C/(1+1))
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr (fun _ _ ↦ ENNReal.ofReal_lt_top)).ne,
    ENNReal.ofReal_ne_top⟩
  refine ⟨2*(C+A.toReal),by positivity,fun s hs ↦ ?_⟩
  rcases le_total 1 s with h | h
  · calc
      _ ≤ ∫⁻ D, outsideEnergy D (current K D) (s-1) ∂observationLaw p := by
        apply lintegral_mono_ae
        filter_upwards [projected_adj_ae hK hn] with D ha
        apply maxOutsideEnergy_le_shift
        intro e
        have he : s((bondEnds (project e)).1,(bondEnds (project e)).2) = s(e.val.1.site,e.val.1.toward) :=
          bondEnds_mk (project e)
        rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx,hy]
        · exact dist_le_one_of_lattice_adj (ha _ e.property)
        · exact dist_le_one_of_lattice_adj (ha _ e.property).symm
      _ ≤ _ := htail (s-1) (by linarith)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 1+(s-1)=s by ring,div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr h),mul_nonneg A.toReal_nonneg hs]
  · calc
      _ ≤ ∫⁻ D, coreBudget + outsideEnergy D (current K D) 1 ∂observationLaw p := by
        apply lintegral_mono_ae
        filter_upwards [projected_adj_ae hK hn,Five.singleBond_currentEnergy_le hK hn] with D ha hb
        exact maxOutsideEnergy_le_core_add D _ s ha hb
      _ ≤ A := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
        exact add_le_add_right (htail 1 zero_le_one) _
      _ = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg A.toReal_nonneg (sub_nonneg.mpr h)]

end BRW.Simplified

