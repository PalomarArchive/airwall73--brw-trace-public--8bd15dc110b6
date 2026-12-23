module

public import BRW.ProofZhuVisitDeficit
public import Mathlib.Analysis.Complex.ExponentialBounds
import all BRW.ProofZhuVisitDeficit
import all BRW.ProofEmptyBondOccupation
import all BRW.OrdinaryPoint
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! The one-tree estimate (5.3) used to start the exploration in rounds
in Lemma 5.2 of the simplified paper. All constants below are uniform
in the box, its specified bond and the starting point of the tree. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Simplified

/-- Probability that an ordinary tree started at x traverses the bond b–e. -/
def bondHit (p : CriticalOffspring) (b e x : Site 5) : ℝ :=
  1 - Five.ordinaryBondAvoidance p b e x

open private ordinaryVisit_crossing nonemptyFamily_eq nonemptyFamily_pos green_upper_dist
  from BRW.ProofZhuVisitDeficit
open BRW.Five (green5 greenPotential radialWeight)
open private green5_nonneg potential_radial_upper from BRW.ProofEmptyBondOccupation
open private green_real second_bound from BRW.OrdinaryPoint

/-- A fresh first child at the first visit to b supplies a crossing to e. -/
theorem bondHit_lower (p : CriticalOffspring) : ∃ a : ℝ, 0 < a ∧
    ∀ (x b e : Site 5), (lattice 5).Adj b e → a / (1 + dist x b)^3 ≤ bondHit p b e x := by
  obtain ⟨C, hC, hvisit⟩ := zhuVisitLowerBound_proved p
  let q := (1 - (p.μ 0).toReal) / 10
  have hq : 0 < q := div_pos ((nonemptyFamily_eq p) ▸ nonemptyFamily_pos p) (by norm_num)
  refine ⟨q*C, mul_pos hq hC, fun x b e hbe ↦ ?_⟩
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (hvisit x b) hq.le).trans (ordinaryVisit_crossing p x b e hbe)

private theorem norm_green_on_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ (x z b : Site 5) (r : ℝ), 1 ≤ r → b ∈ latticeCube z r →
      Real.sqrt (∑ v ∈ latticeCube z r, green5 x v ^ 2) ≤ C * r^3 / (1 + dist x b)^3 := by
  obtain ⟨D, hD, hG⟩ := green_upper_dist
  let S := ∑' v : Site 5, srwGreenInf 5 v ^ 2
  let C := 64 * Real.sqrt S + 27^2 * D
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨C, by unfold C; positivity, fun x z b r hr hb ↦ ?_⟩
  have hbz := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hb
  let H := 1 + dist x b
  have hH : 0 < H := by unfold H; positivity
  change _ ≤ C * r^3 / H^3
  by_cases hn : dist x z ≤ 2*r
  · have hvar : (∑ v ∈ latticeCube z r, green5 x v ^ 2) ≤ S := by
      change (∑ v ∈ latticeCube z r, srwGreenInf 5 (x-v)^2) ≤ _
      rw [← Finset.sum_image (f := fun v ↦ srwGreenInf 5 v ^ 2) sub_right_injective.injOn]
      exact (summable_srwGreenInf_sq 0).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    refine (Real.sqrt_le_sqrt hvar).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hscale : H ≤ 4*r := by dsimp [H]; linarith [dist_triangle x z b]
    calc
      _ ≤ Real.sqrt S * (4*r)^3 := by gcongr
      _ = (64 * Real.sqrt S) * r^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hpoint (v : Site 5) (hv : v ∈ latticeCube z r) : green5 x v ≤ 27*D/H^3 := by
      have hvz := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hv
      have hscale : H ≤ 3 * (1 + dist x v) := by
        dsimp [H]
        linarith [dist_triangle x z b, dist_triangle x v z, dist_comm z v]
      refine (hG x v).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      calc
        _ ≤ D * (3*(1 + dist x v))^3 := by gcongr
        _ = _ := by ring
    have hcard : ((latticeCube z r).card : ℝ) ≤ (3*r)^6 := calc
      _ ≤ (2*r+1)^5 := card_latticeCube_le _ (by linarith)
      _ ≤ (3*r)^5 := by gcongr; linarith
      _ ≤ (3*r)^6 := pow_le_pow_right₀ (by linarith) (by decide)
    have hvar : (∑ v ∈ latticeCube z r, green5 x v ^ 2) ≤ ((3*r)^3 * (27*D/H^3))^2 := calc
      _ ≤ ∑ _v ∈ latticeCube z r, (27*D/H^3)^2 :=
        sum_le_sum fun v hv ↦ pow_le_pow_left₀ (green5_nonneg _ _) (hpoint v hv) _
      _ = ((latticeCube z r).card : ℝ) * (27*D/H^3)^2 := by simp [nsmul_eq_mul]
      _ ≤ (3*r)^6 * (27*D/H^3)^2 := by gcongr
      _ = _ := by ring
    refine (Real.sqrt_le_sqrt hvar).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    calc
      _ = (27^2 * D) * r^3 / H^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)

/-- Both single-tree bounds in the exploration in rounds. The first norm is
that of the mean vector. The second quantity is the mean of its squared norm. -/
theorem oneTree_round (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x z b e : Site 5) (r : ℝ), 1 ≤ r →
      (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
      Real.sqrt (∑ v ∈ latticeCube z r, (∫⁻ t, Ord.visits x v t ∂Ord.law p 5).toReal ^ 2) ≤
        C * r^3 * bondHit p b e x ∧
      (∫⁻ t, ∑ v ∈ latticeCube z r, Ord.visits x v t ^ 2 ∂Ord.law p 5) ≤
        ENNReal.ofReal (C * r^6 * bondHit p b e x) := by
  obtain ⟨a, ha, hhit⟩ := bondHit_lower p
  obtain ⟨B, hB, hnorm⟩ := norm_green_on_cube
  obtain ⟨D, hD, hpot⟩ := potential_radial_upper
  obtain ⟨M, hM₀, hMfin, hsecond⟩ := second_bound (d := 5) p (by decide)
  let C := (B + 8*M.toReal*D)/a
  have hM : 0 < M.toReal := ENNReal.toReal_pos hM₀ hMfin
  have hB' : B/a ≤ C := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le
  have hD' : 8*M.toReal*D/a ≤ C := div_le_div_of_nonneg_right (le_add_of_nonneg_left hB.le) ha.le
  have hg (u v : Site 5) : srwGreen u v = ENNReal.ofReal (green5 u v) := green_real (by decide) u v
  refine ⟨C, by unfold C; positivity, fun x z b e r hr hbe hb _ ↦ ?_⟩
  let H := 1 + dist x b
  have hH : 0 < H := by unfold H; positivity
  have hhit' : a / H^3 ≤ bondHit p b e x := hhit x b e hbe
  have hhit₀ : 0 ≤ bondHit p b e x := (by positivity : 0 ≤ a / H^3).trans hhit'
  constructor
  · simp_rw [Ord.visits_mean, hg,
      ENNReal.toReal_ofReal (green5_nonneg _ _)]
    calc
      _ ≤ B*r^3 / H^3 := hnorm x z b r hr hb
      _ = (B/a) * r^3 * (a/H^3) := by field_simp
      _ ≤ C*r^3*bondHit p b e x := by gcongr
  · have hsum : (∫⁻ t, ∑ v ∈ latticeCube z r, Ord.visits x v t ^ 2 ∂Ord.law p 5) ≤
        ENNReal.ofReal (M.toReal * greenPotential (latticeCube z r) (fun _ ↦ 1) x) := by
      rw [lintegral_finsetSum _ (fun v _ ↦ (Ord.measurable_visits x v).pow_const 2)]
      refine (Finset.sum_le_sum fun v _ ↦ hsecond x v).trans_eq ?_
      simp_rw [hg, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ green5_nonneg x v),
        ENNReal.ofReal_mul M.toReal_nonneg, ENNReal.ofReal_toReal hMfin]
      simp [greenPotential, green5]
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    have hbz := (mem_latticeCube_iff_dist_le _ _ (by linarith : 0 ≤ r)).mp hb
    have hscale : H ≤ 2*(r+dist x z) := by dsimp [H]; linarith [dist_triangle x z b, (dist_nonneg : 0 ≤ dist x z)]
    have hw : radialWeight z r x ≤ 8/H^3 := by
      unfold radialWeight
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ ≤ (2*(r+dist x z))^3 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ M.toReal * (D * r^5 * radialWeight z r x) := by gcongr; exact hpot z x r hr
      _ ≤ M.toReal * (D * r^6 * (8/H^3)) := by
        have hp : r^5 ≤ r^6 := pow_le_pow_right₀ hr (by decide)
        have hrad : 0 ≤ radialWeight z r x := by unfold radialWeight; positivity
        gcongr
      _ = (8*M.toReal*D/a) * r^6 * (a/H^3) := by field_simp
      _ ≤ C * r^6 * bondHit p b e x := by gcongr

open BRW.Five (avoids)
open private ordinaryBondAvoidance_mem_Icc from BRW.ProofEmptyBondOccupation
open private lintegral_coord lintegral_two_coords from BRW.ProofContactsGrowLinearly

/-- Independent ordinary spatial trees for one finite list of roots. The
starting sites are parameters of the visit counts and may coincide. -/
def forestLaw (p : CriticalOffspring) (n : ℕ) : Measure (Fin n → Ord.Sample 5) :=
  BranchingProcess.fieldMeasure (Ord.law p 5)

/-- The joint avoidance probability of a finite forest is at most exp(-M),
where M is the sum of the individual crossing probabilities. -/
theorem forest_avoid_le (p : CriticalOffspring) {n : ℕ} (x : Fin n → Site 5) (b e : Site 5) :
    forestLaw p n {T | ∀ i, T i ∈ avoids b e (x i)} ≤
      ENNReal.ofReal (Real.exp (-(∑ i, bondHit p b e (x i)))) := by
  have he : {T : Fin n → Ord.Sample 5 | ∀ i, T i ∈ avoids b e (x i)} =
      Set.univ.pi (fun i ↦ avoids b e (x i)) := by ext T; simp
  rw [he, forestLaw, BranchingProcess.fieldMeasure, Measure.infinitePi_eq_pi, Measure.pi_pi]
  have hprob (i : Fin n) : Ord.law p 5 (avoids b e (x i)) =
      ENNReal.ofReal (1-bondHit p b e (x i)) := by
    simp only [bondHit, sub_sub_cancel]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [hprob]
  calc
    _ ≤ ∏ i, ENNReal.ofReal (Real.exp (-bondHit p b e (x i))) :=
      Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum, sum_neg_distrib]

/-- Squared ℓ² norm of the pooled visit vector of a finite forest, taken
before averaging over the independent trees. -/
def forestSquare {n : ℕ} (x : Fin n → Site 5) (Q : Finset (Site 5)) (T : Fin n → Ord.Sample 5) : ℝ≥0∞ :=
  ∑ v ∈ Q, (∑ i, Ord.visits (x i) v (T i))^2

/-- The finite-forest second-moment estimate of §5.2. Cross terms factor
under the product law and are bounded by the norms of the two mean vectors. -/
theorem forest_round (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x : Fin n → Site 5) (z b e : Site 5) (r : ℝ),
      1 ≤ r → (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
      let M := ∑ i, bondHit p b e (x i)
      (∫⁻ T, forestSquare x (latticeCube z r) T ∂forestLaw p n) ≤ ENNReal.ofReal (C*r^6*(M+M^2)) := by
  obtain ⟨A, hA, htree⟩ := oneTree_round p
  refine ⟨A+A^2, by positivity, fun {n} x z b e r hr he hb he' ↦ ?_⟩
  let Q := latticeCube z r
  let f (i : Fin n) (v : Site 5) := Ord.visits (x i) v
  let m (i : Fin n) (v : Site 5) := (∫⁻ t, f i v t ∂Ord.law p 5).toReal
  let a (i : Fin n) := bondHit p b e (x i)
  have hnon (i : Fin n) : 0 ≤ a i := sub_nonneg.mpr (ordinaryBondAvoidance_mem_Icc p b e (x i)).2
  have htree' (i : Fin n) := htree (x i) z b e r hr he hb he'
  have hfm (i : Fin n) (v : Site 5) : Measurable (f i v) := Ord.measurable_visits _ _
  have hmean (i : Fin n) (v : Site 5) : (∫⁻ t, f i v t ∂Ord.law p 5) = ENNReal.ofReal (m i v) := by
    apply (ENNReal.ofReal_toReal _).symm
    rw [show (∫⁻ t, f i v t ∂Ord.law p 5) = srwGreen (x i) v from Ord.visits_mean _ _ _, green_real (by decide)]
    exact ENNReal.ofReal_ne_top
  let cross (i j : Fin n) := ∫⁻ T, ∑ v ∈ Q, f i v (T i) * f j v (T j) ∂forestLaw p n
  have hcross (i j : Fin n) : cross i j ≤
      (if i = j then ENNReal.ofReal (A*r^6*a i) else 0) + ENNReal.ofReal (A^2*r^6*(a i*a j)) := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      have hdiag : cross i i = ∫⁻ t, ∑ v ∈ Q, f i v t ^ 2 ∂Ord.law p 5 := by
        unfold cross forestLaw
        simp_rw [← pow_two]
        exact lintegral_coord _ i _ (Finset.measurable_sum _ (fun v _ ↦ (hfm i v).pow_const 2))
      rw [hdiag]
      exact (htree' i).2
    · simp only [hij, ite_false, zero_add]
      have hm (v : Site 5) : Measurable (fun T : Fin n → Ord.Sample 5 ↦ f i v (T i) * f j v (T j)) :=
        ((hfm i v).comp (measurable_pi_apply i)).mul ((hfm j v).comp (measurable_pi_apply j))
      unfold cross forestLaw
      rw [lintegral_finsetSum _ fun v _ ↦ hm v]
      have hm0 (i : Fin n) (v : Site 5) : 0 ≤ m i v := ENNReal.toReal_nonneg
      simp_rw [lintegral_two_coords _ hij (hfm i _) (hfm j _), hmean,
        ← ENNReal.ofReal_mul (hm0 i _),
        ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ mul_nonneg (hm0 i v) (hm0 j v))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.sqrt (∑ v ∈ Q, m i v ^ 2) * Real.sqrt (∑ v ∈ Q, m j v ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Q (m i) (m j)
        _ ≤ (A*r^3*a i)*(A*r^3*a j) :=
          mul_le_mul (htree' i).1 (htree' j).1 (Real.sqrt_nonneg _) (by have := hnon i; positivity)
        _ = _ := by ring
  have hex (T : Fin n → Ord.Sample 5) : forestSquare x Q T =
      ∑ i, ∑ j, ∑ v ∈ Q, f i v (T i) * f j v (T j) := by
    unfold forestSquare
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have hcrossm (i j : Fin n) : Measurable (fun T : Fin n → Ord.Sample 5 ↦
      ∑ v ∈ Q, f i v (T i) * f j v (T j)) :=
    Finset.measurable_sum _ fun v _ ↦
      ((hfm i v).comp (measurable_pi_apply i)).mul ((hfm j v).comp (measurable_pi_apply j))
  let M := ∑ i, a i
  have hM : 0 ≤ M := sum_nonneg fun i _ ↦ hnon i
  let q (i j : Fin n) := (if i=j then A*r^6*a i else 0) + A^2*r^6*(a i*a j)
  have hq (i j : Fin n) : 0 ≤ q i j := by
    have := hnon i
    have := hnon j
    dsimp [q]
    split_ifs <;> positivity
  have hcross' (i j : Fin n) : cross i j ≤ ENNReal.ofReal (q i j) := by
    have hi := hnon i
    have hj := hnon j
    by_cases h : i=j
    · subst j
      simpa only [q, ite_true, ENNReal.ofReal_add (by positivity : 0 ≤ A*r^6*a i)
        (by positivity : 0 ≤ A^2*r^6*(a i*a i))] using hcross i i
    · simpa [q, h] using hcross i j
  change (∫⁻ T, forestSquare x Q T ∂forestLaw p n) ≤ ENNReal.ofReal ((A+A^2)*r^6*(M+M^2))
  simp_rw [hex, lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hcrossm i j,
    lintegral_finsetSum _ fun j _ ↦ hcrossm _ j]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hcross' i j).trans ?_
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hq _ j),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ hq i j))]
  apply ENNReal.ofReal_le_ofReal
  simp only [q, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hm2 : (∑ i, ∑ j, A^2*r^6*(a i*a j)) = A^2*r^6*M^2 := by
    simp [M, pow_two, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [← mul_sum, hm2]
  change A*r^6*M+A^2*r^6*M^2 ≤ _
  nlinarith [mul_nonneg (mul_nonneg hA.le (by positivity : 0 ≤ r^6)) (sq_nonneg M),
    mul_nonneg (mul_nonneg (sq_nonneg A) (by positivity : 0 ≤ r^6)) hM]

/-- The two ways a fresh batch could start another round without a hit have
total probability at most one half. The exhaustion term is included only
when the selected particles had total crossing probability at least one. -/
theorem forest_round_restart_le_half (p : CriticalOffspring) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} (x : Fin n → Site 5) (z b e : Site 5) (r : ℝ),
      1 ≤ r → (lattice 5).Adj b e → b ∈ latticeCube z r → e ∈ latticeCube z r →
      let M := ∑ i, bondHit p b e (x i)
      M ≤ 2 → forestLaw p n
        ({T | ENNReal.ofReal ((A*r^3)^2) ≤ forestSquare x (latticeCube z r) T} ∪
          {T | 1 ≤ M ∧ ∀ i, T i ∈ avoids b e (x i)}) ≤ ENNReal.ofReal (1/2) := by
  obtain ⟨C,hC,hforest⟩ := forest_round p
  let A := Real.sqrt (48*C)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A^2 = 48*C := Real.sq_sqrt (by positivity)
  refine ⟨A,hA,fun {n} x z b e r hr he hb he' ↦ ?_⟩
  intro M hM
  have hM0 : 0 ≤ M := sum_nonneg fun i _ ↦ sub_nonneg.mpr (ordinaryBondAvoidance_mem_Icc p b e (x i)).2
  let Q := latticeCube z r
  let a := (A*r^3)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : Measurable (forestSquare x Q) := Finset.measurable_sum _ fun v _ ↦
    (Finset.measurable_sum _ (fun i _ ↦ (Ord.measurable_visits (x i) v).comp (measurable_pi_apply i))).pow_const 2
  have hquant : C*r^6*(M+M^2) ≤ (1/8)*a := by
    have h6 : M+M^2 ≤ 6 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 2+M by linarith)]
    calc
      _ ≤ C*r^6*6 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by dsimp [a]; rw [mul_pow,hA2]; ring
  have hsize : forestLaw p n {T | ENNReal.ofReal a ≤ forestSquare x Q T} ≤ ENNReal.ofReal (1/8) := by
    apply (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).trans
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/8)]
    exact (hforest x z b e r hr he hb he').trans (ENNReal.ofReal_le_ofReal hquant)
  have havoid : forestLaw p n {T | 1 ≤ M ∧ ∀ i, T i ∈ avoids b e (x i)} ≤ ENNReal.ofReal (3/8) := by
    by_cases h : 1 ≤ M
    · apply (measure_mono (fun _ hh ↦ hh.2 : {T : Fin n → Ord.Sample 5 | 1 ≤ M ∧ ∀ i, T i ∈ avoids b e (x i)}
        ⊆ {T | ∀ i, T i ∈ avoids b e (x i)})).trans
      apply (forest_avoid_le p x b e).trans
      apply ENNReal.ofReal_le_ofReal
      apply (Real.exp_le_exp.mpr (neg_le_neg h)).trans
      rw [Real.exp_neg,inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.exp_one_gt_d9]
    · simp [h]
  exact (measure_union_le _ _).trans ((add_le_add hsize havoid).trans_eq (by norm_num [← ENNReal.ofReal_add]))

end BRW.Simplified
