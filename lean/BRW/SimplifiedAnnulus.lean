module

public import BRW.SimplifiedFiniteSpine
public import BRW.ProofEmptyBondOccupation
public import LatticeProb.Walk.SimpleRandomWalkKernels.GRGrad
import all BRW.OrdinaryPoint
import all BRW.SimplifiedFiniteSpine
import all BRW.OrdinaryStopping

@[expose] public section

/-! The Green density in dimensions at least five of the finite-spine endpoint mixture.
An inner subcube gives the lower normalization bound. The Green gradient
controls moving the starting site by one lattice step. -/

noncomputable section
open LatticeProb MeasureTheory Finset Filter
open scoped ENNReal Topology Classical

namespace BRW.Simplified

open private green_real green_lower_graph step_toward_zero from BRW.OrdinaryPoint
variable {d : ℕ} [NeZero d]

/-- The real Green function in spatial coordinates. -/
abbrev greenAt (x z : Site d) := srwGreenInf d (x-z)

omit [NeZero d] in
/-- Positivity of the transition masses gives nonnegativity of their sum. -/
private theorem greenAt_nonneg (x z : Site d) : 0 ≤ greenAt x z :=
  tsum_nonneg fun n ↦ srwHeat_nonneg n _

/-- In transient dimensions, convert the finite Green sum to real coordinates. -/
private theorem annulus_real (hd : 3 ≤ d) (R : ℕ) (x : Site d) :
    (annulusGreen R x).toReal = ∑ z ∈ spineAnnulus d R, greenAt x z := by
  have hg (z : Site d) : srwGreen x z = ENNReal.ofReal (greenAt x z) := green_real hd x z
  simp only [annulusGreen, hg, ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ greenAt_nonneg x v),
    ENNReal.toReal_ofReal (sum_nonneg fun v _ ↦ greenAt_nonneg x v)]

omit [NeZero d] in
/-- Maximum distance from the origin is bounded by the lattice graph distance. -/
private theorem supDist_le_graph (x : Site d) : dist 0 x ≤ (graphNorm x : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  simp only [Int.dist_eq', Pi.zero_apply, zero_sub, abs_neg, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- Split the Green sum at time R². The initial transition masses sum to at
most one per time and the remaining kernel is uniform in its starting site. -/
private theorem annulus_upper (hd : 5 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 0 < R →
    ∀ x : Site d, (annulusGreen R x).toReal ≤ C * (R : ℝ)^2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+5 := ⟨d-5, by omega⟩
  obtain ⟨D, hD, htail⟩ := exists_srwTimeTail_le k
  refine ⟨1 + 5^(k+5)*D, by positivity, fun {R} hr x ↦ ?_⟩
  let S := spineAnnulus (k+5) R
  have hr0 : 0 < (R : ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have hN : 1 ≤ R^2 := Nat.one_le_pow _ _ hr
  have hpart (z : Site (k+5)) : greenAt x z =
      (∑ n ∈ range (R^2), srwHeat _ n (x-z)) + srwTimeTail _ (R^2) (x-z) := by
    unfold greenAt srwTimeTail srwGreenInf
    rw [tsum_subtype_ge (R^2) (fun n ↦ srwHeat (k+5) n (x-z))]
    have hs := ((summable_nat_add_iff (R^2)).mpr
      (summable_srwHeat (d := k+5) (by omega) (x-z))).sum_add_tsum_nat_add'
        (f := fun n ↦ srwHeat (k+5) n (x-z))
    simpa only [add_comm (R^2)] using hs.symm
  have hshort (n : ℕ) : ∑ z ∈ S, srwHeat _ n (x-z) ≤ 1 := by
    rw [← Finset.sum_image (f := fun z ↦ srwHeat _ n z) (show Function.Injective (fun z : Site (k+5) ↦ x-z) from sub_right_injective).injOn,
      ← tsum_srwHeat (by omega : 0 < k+5) n]
    apply Summable.sum_le_tsum _ (fun z _ ↦ srwHeat_nonneg n z)
    simpa only [mul_one] using (summable_srwHeat_mul (d := k+5) n (fun _ ↦ 1))
  have hs : (S.card : ℝ) ≤ (5*(R:ℝ))^(k+5) := by
    apply (Nat.cast_le.mpr (card_le_card (show S ⊆ latticeCube 0 (2*(R:ℝ)) from sdiff_subset))).trans
    apply (card_latticeCube_le _ (by positivity)).trans
    gcongr
    linarith
  have ht (z : Site (k+5)) : srwTimeTail _ (R^2) (x-z) ≤ D/(R:ℝ)^(k+3) := by
    simpa only [Nat.cast_pow, Real.sqrt_sq hr0.le] using htail _ hN (x-z)
  rw [annulus_real (by omega)]
  change ∑ z ∈ S, greenAt x z ≤ _
  simp_rw [hpart, sum_add_distrib]
  rw [sum_comm]
  have hn := sum_le_sum (s := range (R^2)) (fun n _ ↦ hshort n)
  have hf := sum_le_sum (s := S) (fun z _ ↦ ht z)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow] at hn hf
  have he : (5*(R:ℝ))^(k+5) * (D/(R:ℝ)^(k+3)) = 5^(k+5)*D*(R:ℝ)^2 := by
    rw [mul_pow, show k+5 = (k+3)+2 by omega, pow_add (R:ℝ)]
    field_simp
  linarith only [hn, hf.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq he)]

/-- An inner cube of Rᵈ sites in the annulus gives mass at least cR² at zero. -/
private theorem annulus_lower (hd : 5 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ {R : ℕ}, 0 < R →
    c * (R : ℝ)^2 ≤ (annulusGreen R (0 : Site d)).toReal := by
  obtain ⟨a, ha, hlo⟩ := green_lower_graph (d := d) (by omega)
  let B : ℝ := 1+2*d
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨a/B^(d-2), by positivity, fun {R} hr ↦ ?_⟩
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hr
  let f (v : Fin d → Fin R) : Site d := fun i ↦ (R:ℤ)+1+(v i).val
  have hf : Function.Injective f := by
    intro u v huv
    funext i
    apply Fin.ext
    have := congrFun huv i
    dsimp [f] at this
    omega
  let S := (univ : Finset (Fin d → Fin R)).image f
  have hsub : S ⊆ spineAnnulus d R := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    have hflo : ⌊2*(R:ℝ)⌋ = 2*(R:ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨le_rfl, by linarith⟩
    simp only [spineAnnulus, Finset.mem_sdiff, latticeCube, Finset.mem_Icc, hflo, Int.floor_natCast,
      Pi.le_def, Pi.zero_apply, zero_add, zero_sub, f]
    constructor
    · constructor <;> intro i <;> have := (v i).isLt <;> omega
    · rintro ⟨_, h⟩
      have := h (0 : Fin d)
      omega
  have hp (z : Site d) (hz : z ∈ S) : a / (B*(R:ℝ))^(d-2) ≤ greenAt 0 z := by
    have hm := (mem_latticeCube_iff_dist_le _ _ (by positivity)).mp (mem_sdiff.mp (hsub hz)).1
    have hn : (graphNorm (0-z) : ℝ) ≤ (d:ℝ)*(2*R) := calc
      _ = ∑ i : Fin d, dist ((0 : Site d) i) (z i) := by
        simp only [graphNorm, Nat.cast_sum, Int.dist_eq', Pi.sub_apply, Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ ∑ _ : Fin d, 2*(R:ℝ) := sum_le_sum fun i _ ↦ (dist_le_pi_dist 0 z i).trans hm
      _ = _ := by simp
    apply le_trans _ (hlo _)
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    dsimp [B]
    linarith only [hR, hn]
  rw [annulus_real (by omega)]
  calc
    _ = ∑ _z ∈ S, a / (B*(R:ℝ))^(d-2) := by
      simp [S, card_image_of_injective _ hf, Fintype.card_pi, nsmul_eq_mul, mul_pow]
      nth_rw 1 [show (R:ℝ)^d = (R:ℝ)^(d-2)*(R:ℝ)^2 by rw [← pow_add]; congr 1; omega]
      field_simp
    _ ≤ ∑ z ∈ S, greenAt 0 z := sum_le_sum hp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ greenAt_nonneg 0 z)

/-- Quadratic upper and lower annulus estimates in every dimension of §2. -/
theorem annulusGreen_quadratic_of_five_le (hd : 5 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {R : ℕ}, 0 < R →
      c*(R:ℝ)^2 ≤ (annulusGreen R (0 : Site d)).toReal ∧
      ∀ x : Site d, (annulusGreen R x).toReal ≤ C*(R:ℝ)^2 := by
  obtain ⟨c, hc, hl⟩ := annulus_lower hd
  obtain ⟨C, hC, hu⟩ := annulus_upper hd
  exact ⟨c, C, hc, hC, fun hR ↦ ⟨hl hR, hu hR⟩⟩

/-- In dimension five the normalizing mass at zero is bounded below by cR²,
and the Green mass of the annulus is at most CR² at every starting site. -/
theorem annulusGreen_quadratic :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {R : ℕ}, 0 < R →
      c * (R : ℝ)^2 ≤ (annulusGreen R (0 : Site 5)).toReal ∧
      ∀ x : Site 5, (annulusGreen R x).toReal ≤ C * (R : ℝ)^2 :=
  annulusGreen_quadratic_of_five_le (by decide)

/-- Uniform domination of the finite-prefix density multiplier. -/
theorem annulusGreen_ratio_bounded_of_five_le (hd : 5 ≤ d) : ∃ D : ℝ, 0 < D ∧ ∀ {R : ℕ}, 0 < R → ∀ x : Site d,
    (annulusGreen R x).toReal / (annulusGreen R (0 : Site d)).toReal ≤ D := by
  obtain ⟨c, C, hc, hC, hb⟩ := annulusGreen_quadratic_of_five_le hd
  refine ⟨C/c, div_pos hC hc, fun {R} hR x ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hb hR
  have hpos : 0 < (annulusGreen R (0 : Site d)).toReal := lt_of_lt_of_le (by positivity) hl
  apply (div_le_div_iff₀ hpos hc).mpr
  calc
    _ ≤ C*(R:ℝ)^2*c := mul_le_mul_of_nonneg_right (hu x) hc.le
    _ = C*(c*(R:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hC.le

/-- The density bound in dimension five. -/
theorem annulusGreen_ratio_bounded : ∃ D : ℝ, 0 < D ∧ ∀ {R : ℕ}, 0 < R → ∀ x : Site 5,
    (annulusGreen R x).toReal / (annulusGreen R (0 : Site 5)).toReal ≤ D :=
  annulusGreen_ratio_bounded_of_five_le (by decide)

/-- Translating the starting site by one step changes the Green sum by O(R). -/
private theorem green_diff_one_step (hd : 5 ≤ d) (x : Site d) (a : Dir d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop,
      |(annulusGreen R x).toReal - (annulusGreen R (x+dirVec a)).toReal| ≤ B*(R:ℝ) := by
  obtain ⟨K, hK, hb⟩ := exists_srwGreenInf_gradient d (by omega)
  refine ⟨K*2^(d-1)*5^d, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*graphNorm x+1)] with R hr
  have hr0 : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hx : 2*(graphNorm x : ℝ) ≤ (R:ℝ) := by exact_mod_cast (show 2*graphNorm x ≤ R by omega)
  have hpoint (z : Site d) (hz : z ∈ spineAnnulus d R) :
      |greenAt x z - greenAt (x+dirVec a) z| ≤ K*2^(d-1)/(R:ℝ)^(d-1) := by
    have hfar : (R:ℝ) < dist 0 z := lt_of_not_ge (fun h ↦ (mem_sdiff.mp hz).2
      ((mem_latticeCube_iff_dist_le _ _ hr0.le).mpr h))
    have hnorm : (graphNorm z : ℝ) ≤ graphNorm x + (graphNorm (x-z) : ℝ) := by
      have hn := graphNorm_add_le x (-(x-z))
      rw [graphNorm_neg, show x + -(x-z) = z by abel] at hn
      exact_mod_cast hn
    have hdist := supDist_le_graph z
    have hscale : (R:ℝ) ≤ 2*(1+(graphNorm (x-z) : ℝ)) := by linarith
    have hen : (x+dirVec a-z) ∈ nbrFinset (x-z) := by
      apply mem_biUnion.mpr
      refine ⟨a.1, mem_univ _, ?_⟩
      rcases a with ⟨i, h | h⟩ <;> simp [dirVec_eq_unit, dirVec_eq_neg_unit, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    refine (hb _ _ hen).trans ?_
    rw [show (1-(d:ℝ)) = -((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring, Real.rpow_neg (by positivity), Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ K * (2*(1+(graphNorm (x-z) : ℝ)))^(d-1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hcard : ((spineAnnulus d R).card : ℝ) ≤ (5*(R:ℝ))^d := by
    have hs : spineAnnulus d R ⊆ latticeCube 0 (2*(R:ℝ)) := Finset.sdiff_subset
    apply le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
    apply (card_latticeCube_le _ (by positivity)).trans
    gcongr
    linarith
  rw [annulus_real (by omega), annulus_real (by omega), ← sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ spineAnnulus d R, |greenAt x z - greenAt (x+dirVec a) z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ spineAnnulus d R, K*2^(d-1)/(R:ℝ)^(d-1) := sum_le_sum fun z hz ↦ hpoint z hz
    _ = ((spineAnnulus d R).card : ℝ) * (K*2^(d-1)/(R:ℝ)^(d-1)) := by simp [nsmul_eq_mul]
    _ ≤ (5*(R:ℝ))^d * (K*2^(d-1)/(R:ℝ)^(d-1)) := by gcongr
    _ = _ := by
      rw [mul_pow, show (R:ℝ)^d = (R:ℝ)^(d-1)*(R:ℝ) by rw [← pow_succ]; congr 1; omega]
      field_simp

/-- Sum the one-step differences along a finite path from the origin. -/
private theorem green_diff (hd : 5 ≤ d) (x : Site d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop,
      |(annulusGreen R x).toReal - (annulusGreen R (0 : Site d)).toReal| ≤ B*(R:ℝ) := by
  induction x using (measure (graphNorm (d := d))).wf.induction with
  | h x ih =>
    by_cases hz : x = 0
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun R ↦ by simp [hz]⟩
    obtain ⟨a, ha⟩ := step_toward_zero hz
    obtain ⟨B, hB, hb⟩ := ih (x+dirVec a) (show graphNorm (x+dirVec a) < graphNorm x by omega)
    obtain ⟨K, hK, hk⟩ := green_diff_one_step hd x a
    refine ⟨K+B, by positivity, ?_⟩
    filter_upwards [hk, hb] with R hu hv
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

/-- For each fixed spinal site in dimension at least five the density multiplier
g_R(x)/g_R(0) tends to one as the annular endpoint recedes. -/
theorem annulusGreen_ratio_tendsto_of_five_le (hd : 5 ≤ d) (x : Site d) :
    Tendsto (fun R : ℕ ↦ (annulusGreen R x).toReal / (annulusGreen R (0 : Site d)).toReal)
      atTop (𝓝 1) := by
  obtain ⟨c, _, hc, _, hlo⟩ := annulusGreen_quadratic_of_five_le hd
  obtain ⟨B, hB, hb⟩ := green_diff hd x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (B/(ε*c))
  filter_upwards [hb, eventually_ge_atTop (N+1)] with R hr hR
  have hpos : 0 < R := by omega
  have hpos' : (0:ℝ) < R := by exact_mod_cast hpos
  have hNR : (N:ℝ) ≤ R := by exact_mod_cast (show N ≤ R by omega)
  have hden := (hlo hpos).1
  have hg : 0 < (annulusGreen R (0 : Site d)).toReal := lt_of_lt_of_le (by positivity) hden
  have hB' : B < (R:ℝ)*(ε*c) := (div_lt_iff₀ (mul_pos hε hc)).mp (hN.trans_le hNR)
  rw [Real.dist_eq, div_sub_one hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg]
  calc
    _ ≤ B*(R:ℝ) := hr
    _ < ((R:ℝ)*(ε*c)) * (R:ℝ) := mul_lt_mul_of_pos_right hB' hpos'
    _ = ε*(c*(R:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hε.le

/-- The annulus density ratio at a fixed site in dimension five. -/
theorem annulusGreen_ratio_tendsto (x : Site 5) :
    Tendsto (fun R : ℕ ↦ (annulusGreen R x).toReal / (annulusGreen R (0 : Site 5)).toReal)
      atTop (𝓝 1) := annulusGreen_ratio_tendsto_of_five_le (by decide) x

open private measurable_prefixEvent measurableSet_endpoint from BRW.SimplifiedFiniteSpine
open private step_dist from BRW.OrdinaryStopping

omit [NeZero d] in
/-- The first n spine steps stay in the cube of radius n about the root. -/
private theorem prefix_site_in_cube (ω : SpatialSample d) (n : ℕ) :
    spatialSpine 0 ω n ∈ latticeCube 0 (n : ℝ) := by
  apply (mem_latticeCube_iff_dist_le _ _ (by positivity)).mpr
  induction n with
  | zero => simp [spatialSpine, spine]
  | succ n ih =>
    have h := dist_triangle (0 : Site d) (spatialSpine 0 ω n) (spatialSpine 0 ω (n+1))
    change dist _ _ ≤ _ at ih
    simp only [spatialSpine, spine, position_child, Nat.cast_succ] at h ⊢
    exact h.trans (add_le_add ih (step_dist _ _))

/-- In dimensions at least five the law of every fixed initial portion (including all
its side trees and the distinguished empty slot) converges in total variation.
The bound is uniform over all measurable tests by events on this record. -/
theorem prefix_totalVariation_of_five_le (hd : 5 ≤ d) (p : CriticalOffspring) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Set (SpineRecord d), MeasurableSet S →
      |(finiteSpineLaw p R).real (readPrefix (i+1) ⁻¹' S) -
        (spatialLaw p d).real (truncateSpine (i+1) ⁻¹' S)| < ε := by
  let Q := latticeCube (0 : Site d) ((i+1 : ℕ) : ℝ)
  let q (R : ℕ) (x : Site d) := (annulusGreen R x).toReal / (annulusGreen R (0 : Site d)).toReal
  let err (R : ℕ) := ∑ x ∈ Q, |q R x - 1|
  have ht : Tendsto err atTop (𝓝 0) := by
    have hc (x : Site d) : Tendsto (fun R : ℕ ↦ |q R x - 1|) atTop (𝓝 0) := by
      simpa using ((annulusGreen_ratio_tendsto_of_five_le hd x).sub (tendsto_const_nhds (x := (1:ℝ)))).abs
    simpa [err] using tendsto_finsetSum Q (fun x _ ↦ hc x)
  filter_upwards [ht.eventually_lt_const hε, eventually_ge_atTop 1] with R he hR
  let μ := spatialLaw p d
  let ν := finiteSpineLaw (d := d) p R
  let : IsProbabilityMeasure ν := finiteSpineLaw_isProbability p (by omega) hR
  have lower (S : Set (SpineRecord d)) (hS : MeasurableSet S) :
      μ.real (truncateSpine (i+1) ⁻¹' S) - ν.real (readPrefix (i+1) ⁻¹' S) ≤ err R := by
    let E (x : Site d) := {ω : SpatialSample d | truncateSpine (i+1) ω ∈ S ∧ spatialSpine 0 ω (i+1) = x}
    let H := prefixEvent (i+1) S
    have hE : truncateSpine (i+1) ⁻¹' S = ⋃ x ∈ Q, E x := by
      ext ω
      exact ⟨fun h ↦ Set.mem_iUnion₂.mpr ⟨_, prefix_site_in_cube ω _, h, rfl⟩, fun h ↦ by
        obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp h
        exact hx.1⟩
    have hU : (⋃ x ∈ Q, H x) ⊆ readPrefix (i+1) ⁻¹' S := by
      intro r hr
      obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp hr
      exact hx.2.1
    have hdE : Set.PairwiseDisjoint (↑Q) E := fun _ _ _ _ hxy ↦
      Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.2.symm.trans hy.2)
    have hdH : Set.PairwiseDisjoint (↑Q) H := fun _ _ _ _ hxy ↦
      Set.disjoint_left.mpr fun _ hx hy ↦ hxy (Sum.inr.inj (hx.2.2.symm.trans hy.2.2))
    have hcoef (x : Site d) : ν.real (H x) = q R x * μ.real (E x) := by
      rw [Measure.real, finiteSpineLaw_prefix p R i S hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_mul]
      dsimp only [q, μ, E, Measure.real]
      ring
    calc
      _ ≤ μ.real (truncateSpine (i+1) ⁻¹' S) - ν.real (⋃ x ∈ Q, H x) := sub_le_sub_left (measureReal_mono hU) _
      _ = ∑ x ∈ Q, (μ.real (E x) - ν.real (H x)) := by
        rw [hE, measureReal_biUnion_finset hdE (fun x _ ↦ ((measurable_truncateSpine _) hS).inter
          (measurableSet_endpoint _ x)), measureReal_biUnion_finset hdH (fun x _ ↦ measurable_prefixEvent _ hS x),
          sum_sub_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        rw [hcoef]
        calc
          _ = (1 - q R x) * μ.real (E x) := by ring
          _ ≤ |q R x - 1| * μ.real (E x) := mul_le_mul_of_nonneg_right
            (by rw [abs_sub_comm]; exact le_abs_self _) ENNReal.toReal_nonneg
          _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
  intro S hS
  have h₁ := lower S hS
  have h₂ := lower Sᶜ hS.compl
  rw [Set.preimage_compl, Set.preimage_compl, probReal_compl_eq_one_sub ((measurable_truncateSpine _) hS),
    probReal_compl_eq_one_sub ((measurable_readPrefix _) hS)] at h₂
  apply abs_lt.mpr
  constructor <;> linarith

/-- Total variation convergence of the complete initial bushes in dimension five. -/
theorem prefix_totalVariation (p : CriticalOffspring) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Set (SpineRecord 5), MeasurableSet S →
      |(finiteSpineLaw p R).real (readPrefix (i+1) ⁻¹' S) -
        (spatialLaw p 5).real (truncateSpine (i+1) ⁻¹' S)| < ε :=
  prefix_totalVariation_of_five_le (by decide) p i hε

end BRW.Simplified
