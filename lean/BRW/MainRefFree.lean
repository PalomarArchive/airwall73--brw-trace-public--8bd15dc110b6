module

public import BRW.CutVisitExchange
public import BRW.EternalInverse
public import BRW.ProofShellEstimate
public import BRW.ProofTelescopeEstimate
public import BRW.RecurrenceUnconditional
import all BRW.TransienceOfZhu
import all BRW.ProofOutsideEstimate
import all BRW.OutsideWeightedFive

@[expose] public section

/-! # Theorem 1.6 for the critical offspring law

The visit cutting identity and the reciprocal visit bound give the exterior estimate.
For the full mean in §4.6, sum the uniform one-bond bound in the unit cube and
integrate the dyadic exterior estimates. The same conditional current is used in
the weighted energy and in the telescope. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal
open private gradientRegularity_of_represents aemeasurable_outsideEnergy from BRW.TransienceOfZhu

namespace BRW

/-- Lemma 2.2 in the radius convention of the visit forest estimate. -/
theorem ordinaryRadiusTail_reffree (p : CriticalOffspring) : Cut.OrdinaryRadiusTail p := by
  obtain ⟨C, hC, _, htail⟩ := Ord.survival_radius (d := 5) p
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  have hCB : C ≤ B := le_max_right _ _
  refine ⟨4 * B, by positivity, fun r hr ↦ ?_⟩
  change Ord.law p 5 {t | ENNReal.ofReal r ≤ Ord.radius t} ≤ _
  rcases le_total 1 r with h | h
  · refine (htail r h).trans (ENNReal.ofReal_le_ofReal ?_)
    have hr₀ : 0 < r := zero_lt_one.trans_le h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * (2 * r)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + r ≤ 2 * r) 2) hC.le
      _ = 4 * C * r^2 := by ring
      _ ≤ _ := by gcongr
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Proposition 3.12 on the signed current of the represented, normalized kernel. -/
theorem outsideCurrent_reffree (p : CriticalOffspring) {K : Five.CutIntensity}
    (hDis : Cut.RepresentsCutIntensity p (Five.observationLaw p) K)
    (hNorm : Cut.RootNormalized (Five.observationLaw p) K) :
    Five.OutsideEstimate (Five.observationLaw p) id (Five.current K) :=
  Five.outsideEstimate_current_of_visit_bounds (Cut.cuttingIdentity_visits p) hDis
    (gradientRegularity_of_represents hDis hNorm) hNorm
    (ordinaryRadiusTail_reffree p) (Cut.reciprocal_visits_bound p)

namespace Five

section Geometry

open private measurableSet_allListed measurable_terminalStar measurable_toward
  from BRW.ProofOutsideEstimate
attribute [local instance] Cut.outsideTerminalMeasurable Cut.outsideTerminalInhabited
  Cut.outsideTerminalMeasurableEq Cut.outsideProductMeasurableEq

-- The observation type itself allows arbitrary pairs. On actual draws every
-- projected bond is a lattice step, simultaneously for all candidate edges.
private theorem projected_adj_ae {p : CriticalOffspring} {Q : Measure (Observations 5)}
    {K : CutIntensity} (hDis : Cut.RepresentsCutIntensity p Q K) (hNorm : Cut.RootNormalized Q K) :
    ∀ᵐ D ∂Q, ∀ e ∈ D.pairs, (lattice 5).Adj e.1.site e.1.toward := by
  have hm : MeasurableSet {D : Observations 5 | ∀ e ∈ D.pairs,
      (lattice 5).Adj e.1.site e.1.toward} := by
    have hsites := (measurable_snd.comp measurable_terminalStar).prodMk measurable_toward
    exact measurableSet_allListed (a := fun z : Cut.TestCode ↦ z.2.2.2.1) (by fun_prop)
      (P := fun _ e ↦ (lattice 5).Adj e.1.site e.1.toward)
      ((Set.to_countable {xy : Site 5 × Site 5 | (lattice 5).Adj xy.1 xy.2}).measurableSet.preimage
        (hsites.comp (measurable_fst.comp measurable_snd)))
  have hbad : MeasurableSet {D : Observations 5 | ¬ ∀ e ∈ D.pairs,
      (lattice 5).Adj e.1.site e.1.toward} := hm.compl
  rw [ae_iff, Cut.observation_marginal_of_rootNormalized hDis hNorm hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [finite_bondTerminals_ae p (by decide) (0 : Site 5)] with ω hf
  rw [observationGivenTree, dite_eq_left (show FiniteFibers ω from hf),
    Measure.map_apply (measurable_observed ω) hbad]
  have hdraw : ∀ᵐ z ∂drawLaw ω hf, ∀ e ∈ (observed ω z).pairs,
      (lattice 5).Adj e.1.site e.1.toward := by
    refine Filter.Eventually.of_forall fun z e he ↦ ?_
    obtain ⟨v, _, rfl⟩ := he
    exact v.1.site_adj_toward 0 ω.2
  exact ae_iff.mp hdraw

end Geometry

def coreBonds : Finset Bond :=
  (latticeCube (0 : Site 5) 1).biUnion fun x ↦ (nbrFinset x).image fun y ↦ s(x,y)

open private mem_neighbors_of_adj from BRW.OutsideWeightedFive in
private theorem mem_coreBonds {x y : Site 5} (ha : (lattice 5).Adj x y)
    (hr : rho s(x,y) ≤ 1) : s(x,y) ∈ coreBonds := by
  have h {u v : Site 5} (huv : (lattice 5).Adj u v) (hu : dist u 0 ≤ 1) :
      s(u,v) ∈ coreBonds :=
    Finset.mem_biUnion.mpr ⟨u, (mem_latticeCube_iff_dist_le 0 u zero_le_one).mpr
      (by rwa [dist_comm]), Finset.mem_image.mpr ⟨v, mem_neighbors_of_adj huv, rfl⟩⟩
  have hm : min (dist x 0) (dist y 0) ≤ 1 := by
    unfold rho at hr
    rcases Sym2.eq_iff.mp (bondEnds_mk s(x,y)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [h₁, h₂] at hr
    · exact hr
    · rwa [min_comm]
  rcases min_le_iff.mp hm with hx | hy
  · exact h ha hx
  · rw [Sym2.eq_swap]
    exact h ha.symm hy

private theorem weightedTerm_nonneg {D : Observations 5} (J : Candidate D → ℝ)
    (e : Candidate D) : 0 ≤ weight (project e) * J e ^ 2 / conductance D e := by
  have hρ : 0 ≤ rho (project e) := le_min dist_nonneg dist_nonneg
  unfold weight conductance
  positivity

-- Bound every finite partial sum before taking the supremum. The number
-- of copies of a bond can depend on D, but its total energy is at most 1/8.
private theorem core_energy_le (D : Observations 5) (J : Candidate D → ℝ)
    (ha : ∀ e ∈ D.pairs, (lattice 5).Adj e.1.site e.1.toward)
    (hb : ∀ (b : Bond) (F : Finset (Candidate D)), (∀ e ∈ F, project e = b) →
      (∑ e ∈ F, J e ^ 2 / conductance D e) ≤ (1 : ℝ)/8) :
    (∑' e : Candidate D, if rho (project e) ≤ 1 then
      ENNReal.ofReal (weight (project e) * J e ^ 2 / conductance D e) else 0) ≤
      ∑ b ∈ coreBonds, ENNReal.ofReal (weight b * (1 / 8)) := by
  refine ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_
  rw [← Finset.sum_filter]
  let S := F.filter fun e ↦ rho (project e) ≤ 1
  have hS : ∀ e ∈ S, project e ∈ coreBonds := fun e he ↦
    mem_coreBonds (ha e.val e.property) (Finset.mem_filter.mp he).2
  rw [← Finset.sum_fiberwise_of_maps_to (g := project) hS]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  let G := S.filter fun e ↦ project e = b
  have hG : ∀ e ∈ G, project e = b := fun _ he ↦ (Finset.mem_filter.mp he).2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ weightedTerm_nonneg J e)]
  apply ENNReal.ofReal_le_ofReal
  have hρ : 0 ≤ rho b := le_min dist_nonneg dist_nonneg
  calc
    _ = weight b * (∑ e ∈ G, J e ^ 2 / conductance D e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he ↦ by rw [hG e he, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb b G hG) (by unfold weight; positivity)

open BRW.Five (edgeEnergy shellWeight ratio)
open private shellWeight_bound shell_mean_bound ratio_lt_one from BRW.OutsideWeightedFive

private def weightedExterior (D : Observations 5) (J : Candidate D → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (shellWeight k) * outsideEnergy D J (outsideScale k)

-- An edge at radius in [2^k, 2^(k+1)) lies strictly outside 2^k / 2,
-- including when its radius is exactly a power of two.
private theorem weightedEnergy_le (D : Observations 5) (J : Candidate D → ℝ) :
    (∑' e : Candidate D, ENNReal.ofReal (weight (project e) * J e ^ 2 / conductance D e)) ≤
      (∑' e : Candidate D, if rho (project e) ≤ 1 then
        ENNReal.ofReal (weight (project e) * J e ^ 2 / conductance D e) else 0) +
      weightedExterior D J := by
  let layer (k : ℕ) (e : Candidate D) := ENNReal.ofReal (shellWeight k) *
    (if outsideScale k < rho (project e) then edgeEnergy D J e else 0)
  have hlayer : (∑' e, ∑' k, layer k e) = weightedExterior D J := by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun k ↦ ENNReal.tsum_mul_left
  rw [← hlayer, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun e ↦ ?_
  by_cases hr : rho (project e) ≤ 1
  · rw [ite_eq_left hr]
    exact le_self_add
  rw [ite_eq_right hr, zero_add]
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near (lt_of_not_ge hr).le (by norm_num : 1 < (2 : ℝ))
  have hstep : outsideScale k < rho (project e) :=
    (half_lt_self (by positivity : 0 < (2 : ℝ)^k)).trans_le hlo
  refine le_trans ?_ (ENNReal.le_tsum k)
  unfold layer
  rw [ite_eq_left hstep, edgeEnergy,
    ← ENNReal.ofReal_mul (show 0 ≤ shellWeight k by unfold shellWeight; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (shellWeight_bound _ _ hhi)
    (div_nonneg (sq_nonneg _) (by unfold conductance; positivity))

private theorem weightedExterior_mean_lt_top {Q : Measure (Observations 5)} {K : CutIntensity}
    (hout : OutsideEstimate Q id (current K))
    (hmeas : ∀ k, AEMeasurable (fun D ↦ outsideEnergy D (current K D) (outsideScale k)) Q) :
    (∫⁻ D, weightedExterior D (current K D) ∂Q) < ⊤ := by
  obtain ⟨C, hC, htail⟩ := hout
  let X (k : ℕ) (D : Observations 5) :=
    ENNReal.ofReal (shellWeight k) * outsideEnergy D (current K D) (outsideScale k)
  let M := (3 : ℝ) ^ ((19 : ℝ) / 20) * 2 * C
  have hm (k : ℕ) : AEMeasurable (X k) Q := aemeasurable_const.mul (hmeas k)
  have hint (k : ℕ) : (∫⁻ D, X k D ∂Q) ≤ ENNReal.ofReal (M * ratio ^ k) := by
    unfold X
    rw [lintegral_const_mul'' _ (hmeas k)]
    refine (mul_le_mul_of_nonneg_left
      (htail (outsideScale k) (by unfold outsideScale; positivity))
      (zero_le : 0 ≤ ENNReal.ofReal (shellWeight k))).trans ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ shellWeight k by unfold shellWeight; positivity)]
    exact ENNReal.ofReal_le_ofReal (shell_mean_bound k C hC)
  have hsum : Summable (fun k : ℕ ↦ M * ratio ^ k) :=
    (summable_geometric_of_norm_lt_one ratio_lt_one).mul_left M
  change (∫⁻ D, ∑' k, X k D ∂Q) < ⊤
  rw [lintegral_tsum hm]
  exact (ENNReal.tsum_le_tsum hint).trans_lt hsum.tsum_ofReal_lt_top

private theorem weightedCurrent_of_tsum_lt_top (D : Observations 5) (J : Candidate D → ℝ)
    (h : (∑' e : Candidate D, ENNReal.ofReal (weight (project e) * J e ^ 2 / conductance D e)) < ⊤) :
    WeightedCurrent D J := by
  let W := ∑' e : Candidate D, ENNReal.ofReal (weight (project e) * J e ^ 2 / conductance D e)
  refine ⟨W.toReal + 1, by positivity, fun F ↦ ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (ENNReal.ofReal_le_iff_le_toReal h.ne).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ weightedTerm_nonneg J e)]
  exact ENNReal.sum_le_tsum F

end Five

/-- Lemma 4.10, including the expectation of the full weighted series. -/
theorem weightedCurrent_mean_lt_top_reffree (p : CriticalOffspring) {K : Five.CutIntensity}
    (hDis : Cut.RepresentsCutIntensity p (Five.observationLaw p) K)
    (hNorm : Cut.RootNormalized (Five.observationLaw p) K) :
    (∫⁻ D, ∑' e : Five.Candidate D, ENNReal.ofReal (Five.weight (Five.project e) *
      Five.current K D e ^ 2 / Five.conductance D e) ∂Five.observationLaw p) < ⊤ := by
  let _ := Cut.observation_probability_of_rootNormalized hDis hNorm
  have hCut := Cut.cuttingIdentity_visits p
  have hfin := Five.finitePotentials_of_visit_bounds hCut hDis
    (ordinaryRadiusTail_reffree p) (Cut.reciprocal_visits_bound p)
  have heq := Five.current_eq_potentialCurrent_of_visits hCut hDis
    (gradientRegularity_of_represents hDis hNorm) hfin
  have hfar := Five.weightedExterior_mean_lt_top (outsideCurrent_reffree p hDis hNorm) (by
    intro k
    apply (aemeasurable_outsideEnergy hDis hNorm (Five.outsideScale k)).congr
    filter_upwards [heq] with D hD
    rw [hD])
  let B := ∑ b ∈ Five.coreBonds, ENNReal.ofReal (Five.weight b * (1 / 8))
  have hB : B < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (b := ∫⁻ D, B + Five.weightedExterior D (Five.current K D)
    ∂Five.observationLaw p) (lintegral_mono_ae ?_) ?_
  · filter_upwards [Five.projected_adj_ae hDis hNorm, Five.singleBond_currentEnergy_le hDis hNorm]
      with D ha hb
    exact (Five.weightedEnergy_le D (Five.current K D)).trans
      (add_le_add_left (Five.core_energy_le D (Five.current K D) ha hb) _)
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hB, hfar⟩

/-- Five-dimensional transience on the actual spatial tree. -/
theorem transience_reffree (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨K, hDis, hNorm⟩ := exists_cutIntensity_reffree p
  have hfinite := ae_lt_top' (Five.aemeasurable_weightedCurrentEnergy hDis hNorm)
    (weightedCurrent_mean_lt_top_reffree p hDis hNorm).ne
  have hW : ∀ᵐ D ∂Five.observationLaw p, Five.WeightedCurrent D (Five.current K D) :=
    hfinite.mono fun D hD ↦ Five.weightedCurrent_of_tsum_lt_top D (Five.current K D) hD
  apply Five.transience_of_weighted p K _ (Five.telescopeEstimate_of_at_rate p K hDis hNorm)
    (Five.shellEstimate_of_allRates p)
  filter_upwards [Cut.transfer_cut_observation_ae hDis hW] with ω hω hf
  exact hω.choose_spec

/-- Theorem 1.6, with both branches quantified over the original offspring laws. -/
theorem main_reffree : MainTheoremStatement :=
  ⟨transience_reffree, recurrence_unconditional⟩

end BRW
