module

public import BRW.SimplifiedRealRadius
import all BRW.SimplifiedFiniteSpine
import all BRW.OrdinaryPoint

@[expose] public section

/-! Uniform integrability also for the bounded real radii, including nonempty
annuli below radius one. Extending the spine compares an individual endpoint
with a representative endpoint of the radius-one annulus. -/

noncomputable section
open MeasureTheory LatticeProb Finset Filter
open scoped ENNReal Classical

namespace BRW.Simplified
open Local
open private measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private green_lower_graph green_real from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

/-- Extending the spine by m steps preserves every particle already retained.
The endpoint transition probability is paid only once. -/
theorem endpoint_visit_extension (p : CriticalOffspring) (z z' : Site d) (m : ℕ)
    (w : List ℕ) (v : Site d) :
    endpointMeasure p z (recordVisit w v) * srwMass m z z' ≤ endpointMeasure p z' (recordVisit w v) := by
  let S := recordVisit w v
  let q (z : Site d) (n : ℕ) := spatialLaw p d
    {ω | truncateSpine (n+1) ω ∈ S ∧ spatialSpine 0 ω (n+1) = z}
  have hsum (z : Site d) : endpointMeasure p z S = ∑' n, q z n := by
    rw [endpointMeasure, Measure.sum_apply _ (measurableSet_recordVisit w v)]
    apply tsum_congr
    intro n
    rw [Measure.map_apply (measurable_truncateSpine _) (measurableSet_recordVisit w v),
      Measure.restrict_apply ((measurable_truncateSpine _) (measurableSet_recordVisit w v))]
    rfl
  have hstep (n : ℕ) : q z n * srwMass m z z' ≤ q z' (n+m) := by
    rw [show q z n * srwMass m z z' = _ from (prefix_endpoint_mass p (n+1) m S (measurableSet_recordVisit w v) z z').symm]
    apply measure_mono
    rintro ω ⟨⟨hvisit,_⟩,hend⟩
    change spatialSpine 0 ω (n+1+m) = z' at hend
    refine ⟨?_, by simpa only [Nat.add_right_comm n m 1] using hend⟩
    change (if w ∈ kestenTree ω.1 ∧ ¬ spine ω.1 (n+1+1) <+: w then Sum.inr (position 0 ω.2 w)
      else (Sum.inl () : Unit ⊕ Site d)) = .inr v at hvisit
    change (if w ∈ kestenTree ω.1 ∧ ¬ spine ω.1 (n+m+1+1) <+: w then Sum.inr (position 0 ω.2 w)
      else (Sum.inl () : Unit ⊕ Site d)) = .inr v
    split_ifs at hvisit with hw
    rw [ite_eq_left ⟨hw.1,fun h ↦ hw.2 ((spine_prefix ω.1 (show n+1+1 ≤ n+m+1+1 by omega)).trans h)⟩]
    exact hvisit
  rw [hsum,hsum, ← ENNReal.tsum_mul_right]
  exact (ENNReal.tsum_le_tsum hstep).trans (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ ↦ n+m) (fun _ _ h ↦ Nat.add_right_cancel h) (q z'))

/-- Green mass between any two lattice sites is strictly positive. -/
theorem srwGreen_positive (hd : 3 ≤ d) (x y : Site d) : 0 < srwGreen x y := by
  obtain ⟨c,hc,h⟩ := green_lower_graph hd
  rw [green_real hd, ENNReal.ofReal_pos]
  exact lt_of_lt_of_le (by positivity) (h _)

/-- At every nonnegative radius with a nonempty lattice annulus, the exact
endpoint mixture is a probability measure. -/
theorem realSpineLaw_probability_of_nonempty (p : CriticalOffspring) (hd : 3 ≤ d)
    {r : ℝ} (hr : 0 ≤ r) (h : (realAnnulus d r).Nonempty) :
    IsProbabilityMeasure (realSpineLaw (d := d) p r) := by
  obtain ⟨z,hz⟩ := h
  let S := realAnnulus d r
  have h0 : (0 : Site d) ∉ S := fun hv ↦ (Finset.mem_sdiff.mp hv).2
    ((mem_latticeCube_iff_dist_le _ _ hr).mpr (by simp [hr]))
  have hpos : 0 < cloud p S Set.univ := by
    rw [cloud_univ p S h0]
    exact (srwGreen_positive hd 0 z).trans_le (single_le_sum (f := srwGreen 0) (fun _ _ ↦ zero_le) hz)
  let _ := cloud_finite hd p S h0
  exact ⟨ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top (cloud p S) Set.univ)⟩

/-- At any single endpoint, the event mass for an address is bounded by a
finite multiple of the Kesten mass, uniformly in the address and its site. -/
theorem endpoint_visit_bound (p : CriticalOffspring) (hd : 5 ≤ d) (z : Site d) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ w v, endpointMeasure p z (recordVisit w v) ≤
      B * spatialLaw p d (visit w v) := by
  let T := spineAnnulus d 1
  let g := annulusGreen 1 (0 : Site d)
  obtain ⟨hg,hfin⟩ := annulusGreen_pos_lt_top (by omega : 3 ≤ d) (by decide : 0 < 1) (0 : Site d)
  have hT : T.Nonempty := by
    by_contra! hempty
    change 0 < ∑ v ∈ T, srwGreen 0 v at hg
    simp [hempty] at hg
  obtain ⟨y,hy⟩ := hT
  obtain ⟨m,hm⟩ : ∃ m, srwMass m z y ≠ 0 := by
    by_contra! h
    have := srwGreen_positive (by omega : 3 ≤ d) z y
    simp [srwGreen,h] at this
  obtain ⟨D,hD,hden⟩ := annulusDensity_bound hd
  let a := srwMass m z y
  have hc : cloud p T = g • finiteSpineLaw p 1 := by
    change cloud p T = g • (g⁻¹ • cloud p T)
    rw [smul_smul, ENNReal.mul_inv_cancel hg.ne' hfin.ne, one_smul]
  refine ⟨a⁻¹*g*D, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm) hfin.ne) hD, fun w v ↦ ?_⟩
  have ht : endpointMeasure p y (recordVisit w v) ≤ cloud p T (recordVisit w v) := by
    rw [cloud, Measure.finsetSum_apply]
    exact single_le_sum (f := fun j ↦ endpointMeasure p j (recordVisit w v)) (fun _ _ ↦ zero_le) hy
  rw [hc, Measure.smul_apply, smul_eq_mul] at ht
  have ha : a ≠ ⊤ := by dsimp [a]; rw [srwMass_eq_srwHeat]; exact ENNReal.ofReal_ne_top
  calc
    _ = a⁻¹*(endpointMeasure p z (recordVisit w v)*a) := by rw [mul_left_comm, ENNReal.inv_mul_cancel hm ha, mul_one]
    _ ≤ a⁻¹*(g*(D*spatialLaw p d (visit w v))) := mul_le_mul_right
      ((endpoint_visit_extension p z y m w v).trans (ht.trans (mul_le_mul_right
        (recordVisit_le_of_density p 1 D (hden (by decide)) w v) g))) _
    _ = _ := by ac_rfl

/-- A common address bound for all real radii in the interval [0,1].
An empty annulus has zero measure in the unnormalised endpoint formula. -/
theorem boundedRadius_visit_bound (p : CriticalOffspring) (hd : 5 ≤ d) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ w v,
      realSpineLaw p r (recordVisit w v) ≤ D * spatialLaw p d (visit w v) := by
  choose B hB hb using endpoint_visit_bound p hd
  let C := latticeCube (0 : Site d) 2
  let a := ∑ z ∈ C, (srwGreen 0 z)⁻¹
  let b := ∑ z ∈ C, B z
  have ha : a ≠ ⊤ := ENNReal.sum_ne_top.mpr fun z _ ↦ ENNReal.inv_ne_top.mpr (srwGreen_positive (by omega : 3 ≤ d) _ z).ne'
  have hbfin : b ≠ ⊤ := ENNReal.sum_ne_top.mpr fun z _ ↦ hB z
  refine ⟨a*b,ENNReal.mul_ne_top ha hbfin,fun {r} hr hu w v ↦ ?_⟩
  let S := realAnnulus d r
  have hsub : S ⊆ C := fun z hz ↦ cube_subset (by positivity) (by linarith : 2*r ≤ 2) (Finset.mem_sdiff.mp hz).1
  by_cases hS : S.Nonempty
  · obtain ⟨z,hz⟩ := hS
    have h0 : (0 : Site d) ∉ S := fun h ↦ (Finset.mem_sdiff.mp h).2 ((mem_latticeCube_iff_dist_le _ _ hr).mpr (by simp [hr]))
    have hlo : (cloud p S Set.univ)⁻¹ ≤ a := by
      rw [cloud_univ p S h0]
      exact (ENNReal.inv_le_inv.mpr (single_le_sum (f := srwGreen 0) (fun _ _ ↦ zero_le) hz)).trans
        (single_le_sum (f := fun j ↦ (srwGreen 0 j)⁻¹) (fun _ _ ↦ zero_le) (hsub hz))
    have he : cloud p S (recordVisit w v) ≤ b*spatialLaw p d (visit w v) := by
      rw [cloud, Measure.finsetSum_apply, show b = ∑ z ∈ C, B z from rfl, sum_mul]
      exact (sum_le_sum fun z _ ↦ hb z w v).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le)
    change (cloud p S Set.univ)⁻¹ * cloud p S (recordVisit w v) ≤ _
    exact (mul_le_mul' hlo he).trans_eq (mul_assoc ..).symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    change (cloud p S Set.univ)⁻¹ * cloud p S (recordVisit w v) ≤ _
    simp [he,cloud]

/-- Uniform integrability of the particle counts for every nonnegative real
radius, including every radius for which the annular law is a probability. -/
theorem allRadius_boxCount_uniformIntegrable (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℕ, ∀ {r : ℝ}, 0 ≤ r →
    (∫⁻ x, if (K : ℝ≥0∞) < boxCount Q x then boxCount Q x else 0 ∂realSpineLaw p r) < ε := by
  obtain ⟨K,hK⟩ := realBoxCount_uniformIntegrable p hd Q hε
  obtain ⟨D,hD,hbound⟩ := boundedRadius_visit_bound p hd
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (addressMass_summable p hd Q).ne
  have ht' := (ENNReal.continuous_const_mul (a := 2*D) (by finiteness)).continuousAt.tendsto.comp ht
  obtain ⟨F, hF⟩ := (ht'.eventually_lt_const (show (2*D)*0 < ε by simpa using hε)).exists
  let k := 2*(F.card*Q.card)
  have mono (μ : Measure (SpineRecord d)) (a b : ℕ) (hah : a ≤ b) :
      (∫⁻ x, if (b:ℝ≥0∞) < boxCount Q x then boxCount Q x else 0 ∂μ) ≤
      ∫⁻ x, if (a:ℝ≥0∞) < boxCount Q x then boxCount Q x else 0 ∂μ := by
    apply lintegral_mono
    intro x
    have hc : (a:ℝ≥0∞) ≤ b := by exact_mod_cast hah
    dsimp only
    by_cases h : (b:ℝ≥0∞) < boxCount Q x
    · simp [h,hc.trans_lt h]
    · simp [h]
  refine ⟨max K k, fun {r} hr ↦ ?_⟩
  rcases le_total 1 r with h | h
  · exact (mono _ _ _ (le_max_left K k)).trans_lt (hK h)
  · apply (mono _ _ _ (le_max_right K k)).trans_lt
    calc
      _ ≤ ∫⁻ x, 2 * addressTail Q F x ∂realSpineLaw p r := lintegral_mono fun x ↦ by
        simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using large_boxCount_le_twice_tail Q F x
      _ = 2 * ∫⁻ x, addressTail Q F x ∂realSpineLaw p r := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 2*(D * ∑' w : {w // w ∉ F}, addressMass p Q w) := mul_le_mul_right
        (addressTail_mean_le_of_visits p _ D (hbound hr h) Q F) _
      _ < ε := by simpa only [mul_assoc, Function.comp_def] using hF

/-- The late spinal bushes have uniformly vanishing mean occupation in the
fixed set over all nonnegative real radii. -/
theorem allRadius_spineTail_mean (p : CriticalOffspring) (hd : 5 ≤ d) (Q : Finset (Site d))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ {r : ℝ}, 0 ≤ r →
      (∫⁻ x, finiteSpineTail Q n x ∂realSpineLaw p r) < ε := by
  obtain ⟨D,hD,hbound⟩ := boundedRadius_visit_bound p hd
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (addressMass_summable p hd Q).ne
  obtain ⟨F,hF⟩ := (((ENNReal.continuous_const_mul hD).continuousAt.tendsto.comp ht).eventually_lt_const
    (show D*0 < ε by simpa using hε)).exists
  filter_upwards [eventually_ge_atTop (F.sup List.length),realSpineTail_mean p hd Q hε] with n hn hlarge
  intro r hr
  rcases le_total 1 r with he | he
  · exact hlarge he
  · refine lt_of_le_of_lt ((lintegral_mono (g := addressTail Q F) fun x ↦ ?_).trans
      (addressTail_mean_le_of_visits p _ D (hbound hr he) Q F)) hF
    unfold finiteSpineTail
    rw [← ENNReal.sum_add_tsum_compl F]
    rw [Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun h ↦ h.1.not_ge ((Finset.le_sup hw).trans hn), zero_add]
    exact ENNReal.tsum_le_tsum fun w ↦ by split_ifs <;> simp

end BRW.Simplified
