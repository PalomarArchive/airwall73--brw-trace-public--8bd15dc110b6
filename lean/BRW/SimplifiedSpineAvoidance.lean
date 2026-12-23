module

public import BRW.SimplifiedHole
public import BRW.SimplifiedSpineFlow
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! The spinal contribution to Lemma 5.2. Each visit to the specified cube
has a uniformly positive chance, of order r⁻³, to produce a side-tree hit. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal

namespace BRW.Simplified
open Five
open BRW.Five (ordinarySpatialLaw OrdinarySample occupationWeight ordinaryMoment ordinaryScore childScore
  bondAverageENN sizeBiasedGeneratingENN readKesten prefixProduct sampledSpine sideSubtree)
open private childBondAvoidance_mem_Icc ordinaryBondAvoidance_mem_Icc ordinaryMoment_zero
  ordinaryScore_zero ordinaryScore_ignoring_root measurable_ordinaryScore measurable_childScore
  lintegral_childScore bondAverageENN_ofReal sizeBiasedGeneratingENN_le lintegral_prefixProduct_le
  sampledSpine_eq sideSubtree_avoids measurableSet_missingBond from BRW.ProofEmptyBondOccupation
open private measurable_spatialSpine from BRW.ProofTelescopeEstimate

/-- The number of spinal visits before time N, counting only visits to Q. -/
def spineVisitPrefix (Q : Finset (Site 5)) (N : ℕ) (ω : SpatialSample 5) : ℕ :=
  ∑ n ∈ range N, if spatialSpine 0 ω n ∈ Q then 1 else 0

/-- The finite-spine visit counts have an exponential moment on the event
that the original simple trace misses the bond. The constant is uniform in
the time cutoff, the box and its bond. -/
theorem spine_missing_exp_moment (p : CriticalOffspring) : ∃ c : ℝ, 0 < c ∧
    ∀ (z b e : Site 5) (r : ℝ), 1 ≤ r → (lattice 5).Adj b e →
    b ∈ latticeCube z r → e ∈ latticeCube z r → ∀ N : ℕ,
    (∫⁻ ω, if ¬ presentBond 0 ω b e then ENNReal.ofReal (Real.exp
      ((c/r^3)*(spineVisitPrefix (latticeCube z r) N ω : ℝ))) else 0 ∂spatialLaw p 5) ≤ 1 := by
  obtain ⟨a,ha,hdef⟩ := zhuVisitBondDeficit_of_visitLowerBound p (zhuVisitLowerBound_proved p)
  obtain ⟨k,hk,hpk⟩ := Colonies.exists_bud_offspring_count p
  let q := (p.sizeBiased k).toReal
  have hq : 0 < q := ENNReal.toReal_pos
    (mul_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)) hpk.ne') (p.sizeBiased.apply_ne_top k)
  let c := q*a/8
  refine ⟨c,by dsimp [c]; positivity,fun z b e r hr he hb he' N ↦ ?_⟩
  let Q := latticeCube z r
  let γ (x : Site 5) : ℝ := if x ∈ Q then c/r^3 else 0
  let w (x : Site 5) := ENNReal.ofReal (Real.exp (γ x))
  let F x := ordinaryScore b e x Q 0 0
  let G x := childScore b e x F
  have hmG x : Measurable (G x) := measurable_childScore _ _ _ _ (fun v ↦ measurable_ordinaryScore _ _ _ _ _ _)
  have hint (x) : (∫⁻ X, G x X ∂ordinarySpatialLaw p) = ENNReal.ofReal (childBondAvoidance p b e x) := by
    rw [show G x = childScore b e x F from rfl, lintegral_childScore _ _ _ _ _
      (fun v ↦ measurable_ordinaryScore _ _ _ _ _ _) (fun v f _ _ h ↦ ordinaryScore_ignoring_root _ _ _ _ _ _ f h)]
    change bondAverageENN b e (fun v ↦ ordinaryMoment p b e v Q 0 0) x = _
    simp_rw [ordinaryMoment_zero]
    exact bondAverageENN_ofReal b e (fun v ↦ (ordinaryBondAvoidance_mem_Icc p b e v).1) x
  have hgap (x) : γ x ≤ q*(1-childBondAvoidance p b e x) := by
    by_cases hx : x ∈ Q
    · have hd := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hx
      have hweight : (1:ℝ)/8 ≤ occupationWeight z r x := by
        have ht : dist x z / r ≤ 1 := (div_le_one (by linarith)).mpr ((dist_comm x z) ▸ hd)
        have hd2 : (1 + dist x z/r)⁻¹ ≥ (1:ℝ)/2 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        calc
          (1:ℝ)/8 = ((1:ℝ)/2)^3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hd2 _
      rw [show γ x = c/r^3 from ite_eq_left hx]
      calc
        _ = q*(a*(1/8)/r^3) := by dsimp [c]; ring
        _ ≤ q*(a*occupationWeight z r x/r^3) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdef z b e r hr he hb he' x) hq.le
    · rw [show γ x = 0 from ite_eq_right hx]
      exact mul_nonneg hq.le (sub_nonneg.mpr (childBondAvoidance_mem_Icc p b e x).2)
  have hfactor x : w x * sizeBiasedGeneratingENN p (∫⁻ X, G x X ∂ordinarySpatialLaw p) ≤ 1 := by
    rw [hint x]
    have hU := childBondAvoidance_mem_Icc p b e x
    have he' : 1-q*(1-childBondAvoidance p b e x) ≤ Real.exp (-(γ x)) := by
      linarith [hgap x, Real.add_one_le_exp (-(γ x))]
    calc
      _ ≤ w x * ENNReal.ofReal (Real.exp (-(γ x))) := mul_le_mul_right
        ((sizeBiasedGeneratingENN_le p hk hU.1 hU.2).trans (ENNReal.ofReal_le_ofReal he')) _
      _ = 1 := by dsimp only [w]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel]; simp
  have hP := lintegral_prefixProduct_le p 0 G hmG w hfactor N Set.univ MeasurableSet.univ
  simp only [Set.mem_univ,ite_true,Set.preimage_univ,measure_univ] at hP
  apply (lintegral_mono (g := fun ω ↦ prefixProduct 0 G w N (readKesten ω)) (fun ω ↦ ?_)).trans hP
  dsimp only
  by_cases h : ¬ presentBond 0 ω b e
  · rw [ite_eq_left h]
    have hg (n j : ℕ) (hj : j ∈ range ((ω.1.1 n).1-1)) :
        G (spatialSpine 0 ω n) (sideSubtree ω ⟨n,j⟩) = 1 := by
      obtain ⟨hno,ha⟩ := sideSubtree_avoids b e 0 ω h ⟨n,j⟩ (mem_range.mp hj)
      simp only [G,childScore,ite_eq_right hno,F,ordinaryScore_zero,ite_eq_left ha]
    have hprod : prefixProduct 0 G w N (readKesten ω) = ∏ n ∈ range N, w (spatialSpine 0 ω n) := by
      unfold prefixProduct
      apply prod_congr rfl
      intro n _
      change w (sampledSpine 0 _ n) * (∏ j ∈ range ((ω.1.1 n).1-1), G (sampledSpine 0 _ n) (sideSubtree ω ⟨n,j⟩)) = _
      have hsp : sampledSpine 0 (readKesten ω).2.1 n = spatialSpine 0 ω n := congrFun (sampledSpine_eq 0 ω) n
      rw [hsp,prod_eq_one (hg n),mul_one]
    rw [hprod]
    have hsum : c/r^3 * (spineVisitPrefix Q N ω : ℝ) = ∑ n ∈ range N, γ (spatialSpine 0 ω n) := by
      simp only [spineVisitPrefix,Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum, γ,
        mul_ite, mul_one, mul_zero]
    rw [hsum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  · rw [ite_eq_right h]; exact zero_le

/-- On avoidance by the whole simple trace, the spinal visit count itself
has an exponential tail at scale r³, uniformly over radii and specified bonds. -/
theorem spine_missing_tail (p : CriticalOffspring) : ∃ c : ℝ, 0 < c ∧ ∀ (z b e : Site 5) (r t : ℝ),
    1 ≤ r → (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
    1 ≤ t → spatialLaw p 5 {ω | ¬ presentBond 0 ω b e ∧ ENNReal.ofReal (t*r^3) < spineBoxVisits (latticeCube z r) ω} ≤
      ENNReal.ofReal (Real.exp (-c*t)) := by
  obtain ⟨c,hc,hmom⟩ := spine_missing_exp_moment p
  refine ⟨c,hc,fun z b e r t hr he hb he' ht ↦ ?_⟩
  let Q := latticeCube z r
  let μ := spatialLaw p 5
  let A (N : ℕ) := {ω : SpatialSample 5 | ¬ presentBond 0 ω b e ∧ t*r^3 < (spineVisitPrefix Q N ω : ℝ)}
  have hC (N) : Measurable (spineVisitPrefix Q N) := Finset.measurable_sum _ fun n _ ↦
    Measurable.ite ((measurable_spatialSpine n) Q.measurableSet) measurable_const measurable_const
  have hA (N) : MeasurableSet (A N) := (measurableSet_missingBond b e 0).inter
    (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ ↦ (k:ℝ))).comp (hC N)))
  have hbound N : μ (A N) ≤ ENNReal.ofReal (Real.exp (-c*t)) := by
    let a := ENNReal.ofReal (Real.exp (c*t))
    have hi : a * μ (A N) ≤ 1 := by
      rw [← lintegral_indicator_const (hA N)]
      apply (lintegral_mono (fun ω ↦ ?_)).trans (hmom z b e r hr he hb he' N)
      by_cases h : ω ∈ A N
      · rw [Set.indicator_of_mem h]
        obtain ⟨hmiss,hv⟩ := h
        dsimp only
        rw [ite_eq_left hmiss]
        apply ENNReal.ofReal_le_ofReal ∘ Real.exp_le_exp.mpr
        calc
          _ = c/r^3 * (t*r^3) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hv.le (by positivity)
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    rw [show -c*t = -(c*t) by ring, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    have hne : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hfin : a ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      _ = a⁻¹ * (a * μ (A N)) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hne hfin,one_mul]
      _ ≤ a⁻¹*1 := mul_le_mul_right hi _
      _ = _ := mul_one _
  have hmono : Monotone A := by
    intro i j hij ω h
    refine ⟨h.1,h.2.trans_le ?_⟩
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun _ _ _ ↦ Nat.zero_le _)
      : spineVisitPrefix Q i ω ≤ spineVisitPrefix Q j ω)
  refine (measure_mono (t := ⋃ N, A N) ?_).trans ?_
  · rintro ω ⟨hm,hv⟩
    rw [spineBoxVisits,ENNReal.tsum_eq_iSup_nat,lt_iSup_iff] at hv
    obtain ⟨N,hN⟩ := hv
    apply Set.mem_iUnion.mpr
    refine ⟨N,hm,?_⟩
    have hn : (spineVisitPrefix Q N ω : ℝ≥0∞) = ∑ n ∈ range N, (Q : Set (Site 5)).indicator 1 (spatialSpine 0 ω n) := by
      simp [spineVisitPrefix,Set.indicator_apply]
    rw [← hn,← ENNReal.ofReal_natCast] at hN
    exact lt_of_not_ge fun h ↦ hN.not_ge (ENNReal.ofReal_le_ofReal h)
  · rw [hmono.measure_iUnion]
    exact iSup_le hbound

end BRW.Simplified
