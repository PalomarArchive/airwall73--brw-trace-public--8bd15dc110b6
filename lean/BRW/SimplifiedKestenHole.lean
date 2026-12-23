module

public import BRW.SimplifiedSideBushes
public import BRW.SimplifiedShellEstimate
import all BRW.ProofEmptyBondOccupation

@[expose] public section

/-! The last paragraph of Lemma 5.2. A uniform estimate for arbitrary finite
ordinary forests implies the claimed estimate for the whole Kesten tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset Filter
open scoped Classical ENNReal

namespace BRW.Simplified
open Five
open BRW.Five (readKesten readSpine seenWords seenSideWords seenSpineWords prefixIndices sideAddress
  sideSubtree sampledSpine spineAddress)
open BRW.Five (finite_depth)
open private seenWords_mem_tree eventually_seenWords spine_side_disjoint seenSideWords_disjoint
  sideAddress_injective sideSubtree_position sampledSpine_eq spineAddress_eq spineAddress_length from
  BRW.ProofEmptyBondOccupation

/-- In a fixed finite spatial box one finite list of complete side bushes,
together with the spine, bounds the true local times at all sites simultaneously. -/
theorem box_visits_le_spine_add_side (p : CriticalOffspring) (Q : Finset (Site 5)) :
    ∀ᵐ ω ∂spatialLaw p 5, ∃ N, ∀ w ∈ Q, particleLocalTime 0 ω w ≤
      spineBoxVisits {w} ω + sideVisits N (readKesten ω) w := by
  filter_upwards [finite_particles_at_all_sites p (by decide : 4 < 5) (0 : Site 5)] with ω hf
  have hsoon : ∀ᶠ N in atTop, ∀ w ∈ Q, ∀ v ∈ (hf w).toFinset, v ∈ seenWords ω N := by
    rw [Finset.eventually_all]; intro w _
    rw [Finset.eventually_all]; exact fun v hv ↦ eventually_seenWords ω ((hf w).mem_toFinset.mp hv).1
  obtain ⟨N,hN⟩ := hsoon.exists
  refine ⟨N,fun w hw ↦ ?_⟩
  let a (v : List ℕ) : ℝ≥0∞ := if position 0 ω.2 v = w then 1 else 0
  have htotal : particleLocalTime 0 ω w = ∑ v ∈ seenWords ω N, a v := by
    have hz (v : List ℕ) (hv : v ∉ seenWords ω N) : ¬(v ∈ kestenTree ω.1 ∧ position 0 ω.2 v = w) :=
      fun h ↦ hv (hN w hw v ((hf w).mem_toFinset.mpr h))
    unfold particleLocalTime localTime
    refine (tsum_eq_sum (s := seenWords ω N) (fun v hv ↦ ite_eq_right (hz v hv))).trans ?_
    apply sum_congr rfl; intro v hv
    change (if v ∈ kestenTree ω.1 ∧ position 0 ω.2 v = w then 1 else 0) = a v
    simp [a,seenWords_mem_tree ω N hv]
  have hsp : (∑ v ∈ seenSpineWords ω.1.1 N, a v) ≤ spineBoxVisits {w} ω := by
    have hi : Function.Injective (spineAddress ω.1.1) := fun i j h ↦
      (spineAddress_length _ i).symm.trans ((congrArg List.length h).trans (spineAddress_length _ j))
    rw [seenSpineWords,sum_image hi.injOn]
    simpa only [a,spineAddress_eq,spatialSpine,spineBoxVisits,Finset.coe_singleton,Set.indicator_apply,
      Set.mem_singleton_iff,Pi.one_apply] using (ENNReal.sum_le_tsum (f := fun n ↦
        if position 0 ω.2 (spine ω.1 n) = w then (1:ℝ≥0∞) else 0) (range N))
  have hside (i) : (∑ v ∈ seenSideWords ω N i, a v) ≤ Ord.visits (sideStart (readKesten ω) i) w (sideTree (readKesten ω) i) := by
    have hi : Function.Injective (sideAddress ω.1.1 i) := by
      intro l l' h
      have he : (i,l) = (i,l') := sideAddress_injective ω.1.1 h
      exact congrArg Prod.snd he
    rw [seenSideWords,sum_image hi.injOn]
    let S := (finite_depth (sideSubtree ω i).1 N).toFinset
    change (∑ v ∈ S, a (sideAddress ω.1.1 i v)) ≤ Ord.visits _ w (sideSubtree ω i)
    apply le_trans _ (ENNReal.sum_le_tsum (f := fun v ↦ if v ∈ ordinaryTree (sideSubtree ω i).1 ∧
      position (sideStart (readKesten ω) i) (sideSubtree ω i).2 v = w then (1:ℝ≥0∞) else 0) S)
    apply sum_le_sum; intro v hv
    have ht := ((finite_depth (sideSubtree ω i).1 N).mem_toFinset.mp hv).1
    have he : sideStart (readKesten ω) i = spatialSpine 0 ω i.1 + dirVec ((sideSubtree ω i).2 []) :=
      congrArg (fun Y : ℕ → Site 5 ↦ Y i.1 + dirVec ((sideSubtree ω i).2 [])) (sampledSpine_eq 0 ω)
    simp only [a,he,ht,true_and,sideSubtree_position,le_refl]
  rw [htotal,seenWords,sum_union (spine_side_disjoint ω N),
    sum_biUnion (fun _ _ _ _ h ↦ seenSideWords_disjoint ω N h)]
  exact add_le_add hsp (sum_le_sum fun i _ ↦ hside i)

/-- Single-site spine counts add to the visit count of the whole box. -/
theorem sum_singleton_spineVisits (Q : Finset (Site 5)) (ω : SpatialSample 5) :
    (∑ w ∈ Q, spineBoxVisits {w} ω) = spineBoxVisits Q ω := by
  unfold spineBoxVisits
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  apply tsum_congr; intro n
  simp [Set.indicator_apply,eq_comm]

/-- If both the spine count and the side-forest norm are at most u, the
squared norm of the whole visit vector is at most 8u². This estimate uses
extended local times and permits infinite values off the tested event. -/
theorem box_square_le_of_parts (Q : Finset (Site 5)) (L S B : Site 5 → ℝ≥0∞)
    (hL : ∀ w ∈ Q, L w ≤ S w+B w) (u : ℝ≥0∞)
    (hS : (∑ w ∈ Q, S w) ≤ u) (hB : (∑ w ∈ Q, B w^2) ≤ u^2) :
    (∑ w ∈ Q, L w ^ 2) ≤ 8*u^2 := by
  have hp w (hw : w ∈ Q) : L w^2 ≤ 4*S w^2+4*B w^2 := by
    rcases le_total (S w) (B w) with h | h
    · apply le_add_of_nonneg_of_le zero_le
      exact (pow_le_pow_left' ((hL w hw).trans (add_le_add_left h _)) 2).trans_eq (by ring)
    · apply le_add_of_le_of_nonneg _ zero_le
      exact (pow_le_pow_left' ((hL w hw).trans (add_le_add_right h _)) 2).trans_eq (by ring)
  have hsq : (∑ w ∈ Q, S w ^ 2) ≤ u^2 := (sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ zero_le)).trans (pow_le_pow_left' hS 2)
  calc
    _ ≤ ∑ w ∈ Q, (4*S w^2+4*B w^2) := sum_le_sum hp
    _ = 4*(∑ w ∈ Q, S w^2)+4*(∑ w ∈ Q, B w^2) := by rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ 4*u^2+4*u^2 := add_le_add (mul_le_mul_right hsq _) (mul_le_mul_right hB _)
    _ = _ := by ring

/-- The uniform missing-bond estimate for arbitrary finite ordinary forests
implies the full no-logarithm estimate for the infinite Kesten tree. -/
theorem missingBondTail_of_forest (p : CriticalOffspring) (hF : ForestHoleTail p) : MissingBondTail p := by
  obtain ⟨C,f,hC,hf,hforest⟩ := hF
  obtain ⟨s,hs,hsp⟩ := spine_missing_tail p
  let c := min f s / 3
  have hc : 0 < c := by dsimp [c]; positivity
  let D := 1+C+Real.exp (3*c)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,c,hD,hc,fun z b e r t hr ht ha hb he ↦ ?_⟩
  by_cases h3 : 3 ≤ t
  · let Q := latticeCube z r
    let u := ENNReal.ofReal (t/3*r^3)
    let A := {ω : SpatialSample 5 | ¬ presentBond 0 ω b e ∧ u < spineBoxVisits Q ω}
    let B := {ω : SpatialSample 5 | ¬ presentBond 0 ω b e ∧ ENNReal.ofReal ((t/3*r^3)^2) <
      ⨆ N, ∑ w ∈ Q, (sideVisits N (readKesten ω) w)^2}
    have hsub : holeEvent z b e r t ≤ᵐ[spatialLaw p 5] (A ∪ B) := by
      filter_upwards [box_visits_le_spine_add_side p Q] with ω hw hh
      obtain ⟨N,hN⟩ := hw
      by_contra hn
      have hS : spineBoxVisits Q ω ≤ u := le_of_not_gt (fun hv ↦ hn (Or.inl ⟨hh.1,hv⟩))
      have hB : (⨆ n, ∑ w ∈ Q, (sideVisits n (readKesten ω) w)^2) ≤ ENNReal.ofReal ((t/3*r^3)^2) :=
        le_of_not_gt fun hv ↦ hn (Or.inr ⟨hh.1,hv⟩)
      rw [ENNReal.ofReal_pow (by positivity)] at hB
      have h := box_square_le_of_parts Q _ _ _ hN u ((sum_singleton_spineVisits Q ω).le.trans hS)
        ((le_iSup (fun n ↦ ∑ w ∈ Q, (sideVisits n (readKesten ω) w)^2) N).trans hB)
      apply hh.2.not_ge (h.trans ?_)
      rw [show (8:ℝ≥0∞) = ENNReal.ofReal (8:ℝ) by norm_num,show u = _ from rfl,
        ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal; nlinarith [sq_nonneg (t*r^3)]
    have hA := hsp z b e r (t/3) hr ha hb he (by linarith)
    have hB := allSideBushes_probability p z b e r (t/3) _ (fun n y ↦ hforest n y z b e r _ hr (by linarith) ha hb he)
    have hexp (v : ℝ) (hv : min f s ≤ v) : Real.exp (-v*(t/3)) ≤ Real.exp (-c*t) := by
      apply Real.exp_le_exp.mpr; dsimp only [c]; nlinarith only [mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ t)]
    apply ((measure_mono_ae hsub).trans (measure_union_le A B)).trans ((add_le_add hA hB).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (-c*t)+C*Real.exp (-c*t) := add_le_add (hexp s (min_le_right _ _))
        (mul_le_mul_of_nonneg_left (hexp f (min_le_left _ _)) hC.le)
      _ ≤ _ := by dsimp [D]; nlinarith [mul_nonneg (Real.exp_nonneg (3*c)) (Real.exp_nonneg (-c*t))]
  · apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    calc
      1 ≤ Real.exp (3*c+-c*t) := Real.one_le_exp (by nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h3) hc])
      _ = Real.exp (3*c)*Real.exp (-c*t) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Real.exp_nonneg _)

/-- A uniform finite-forest tail alone suffices for the log-squared shell
estimate if one uses the already proved visit-cut version of Corollary 4.3. -/
theorem shell_energy_of_forestTail (p : CriticalOffspring) (hF : ForestHoleTail p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^2) := by
  obtain ⟨K,hK,hn⟩ := exists_cutIntensity_reffree p
  exact shell_energy_of_hole_and_exterior p (missingBondTail_of_forest p hF) hK hn (maxOutsideCurrent_of_visits p hK hn)

end BRW.Simplified
