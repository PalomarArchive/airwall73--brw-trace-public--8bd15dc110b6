module

public import BRW.Model
public import Mathlib.Probability.StrongLaw

@[expose] public section

/-! Contacts across a spine cut and the probabilistic argument of §§5.4–5.5.
Block number `m` refers to the experiment at spine edge `3*m+1`.  The contact
bound is required uniformly in all spine indices. No independence is assumed
between the contacts and the successful-block events. -/

noncomputable section

open MeasureTheory ProbabilityTheory LatticeProb Filter Finset
open scoped ENNReal Topology Classical

namespace BRW.Recurrence

variable {d : ℕ}

/-- Ordered pairs with first particle on the root side of the cut and second
particle below its far endpoint, occupying nearest-neighbour sites. -/
def IsSpineContact (n : ℕ) (ω : SpatialSample d) (w : List ℕ × List ℕ) : Prop :=
  w.1 ∈ kestenTree ω.1 ∧ w.2 ∈ kestenTree ω.1 ∧
    ¬ (spine ω.1 (n + 1) <+: w.1) ∧ (spine ω.1 (n + 1) <+: w.2) ∧
    (lattice d).Adj (position 0 ω.2 w.1) (position 0 ω.2 w.2)

/-- The extended nonnegative count allows an infinite fibre in the definition. -/
def contactCount (n : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' w : List ℕ × List ℕ, if IsSpineContact n ω w then 1 else 0

theorem measurable_contactCount (n : ℕ) :
    Measurable (contactCount (d := d) n) := by
  have hp (w : List ℕ) :
      MeasurableSet {ω : SpatialSample d | spine ω.1 (n+1) <+: w} := by
    have heq : {ω : SpatialSample d | spine ω.1 (n+1) <+: w} =
        Prod.fst ⁻¹' {t : KestenSample | w.take (n+1) = spine t (n+1)} := by
      ext ω
      change (spine ω.1 (n+1) <+: w) ↔ w.take (n+1) = spine ω.1 (n+1)
      rw [List.prefix_iff_eq_take, length_spine, eq_comm]
    rw [heq]
    exact measurable_fst (measurableSet_eq_spine (w.take (n+1)) (n+1))
  apply Measurable.tsum
  intro w
  apply Measurable.ite _ measurable_const measurable_const
  have ha : MeasurableSet {ω : SpatialSample d |
      (lattice d).Adj (position 0 ω.2 w.1) (position 0 ω.2 w.2)} := by
    let t := {q : Site d × Site d | (lattice d).Adj q.1 q.2}
    exact (((measurable_position 0 w.1).prodMk (measurable_position 0 w.2)).comp
      measurable_snd) (Set.to_countable t).measurableSet
  exact (measurable_fst (measurableSet_mem_kestenTree w.1)).inter
    ((measurable_fst (measurableSet_mem_kestenTree w.2)).inter
      ((hp w.1).compl.inter ((hp w.2).inter ha)))

/-- A choice of distinct contact pairs, one for each edge of a finite cut,
bounds its cardinal even before knowing that the contact count is finite. -/
theorem cutSize_le_contactCount_of_embedding (n : ℕ) (ω : SpatialSample d)
    (size : ℕ) (f : Fin size ↪ List ℕ × List ℕ) (hf : ∀ i, IsSpineContact n ω (f i)) :
    (size : ℝ≥0∞) ≤ contactCount n ω := by
  let g (w : List ℕ × List ℕ) : ℝ≥0∞ := if IsSpineContact n ω w then 1 else 0
  calc
    (size : ℝ≥0∞) = ∑' i : Fin size, g (f i) := by simp [g, hf, tsum_fintype]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective f.injective g

/-- The two endpoints of the cut spine edge itself give a contact. -/
theorem one_le_contactCount (n : ℕ) (ω : SpatialSample d) : 1 ≤ contactCount n ω := by
  let pair := (spine ω.1 n, spine ω.1 (n+1))
  let f : Fin 1 ↪ List ℕ × List ℕ := ⟨fun _ ↦ pair, fun _ _ _ ↦ Subsingleton.elim ..⟩
  have hc : IsSpineContact n ω pair := by
    refine ⟨spine_mem_kestenTree ω.1 n, spine_mem_kestenTree ω.1 (n+1), fun h ↦ ?_, List.prefix_refl _, ?_⟩
    · simpa [pair] using h.length_le
    · exact position_child_adj _ _ _ _
  simpa only [Nat.cast_one] using cutSize_le_contactCount_of_embedding n ω 1 f (fun _ ↦ hc)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform-tightness assertion of Lemma 5.9. A single cutoff works for
all spine indices. Natural cutoffs suffice by monotonicity of the thresholds. -/
def ContactsGrowLinearly (μ : Measure Ω) (P : ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, 0 < K ∧
    ∀ n, μ {ω | ((K * (n+1) : ℕ) : ℝ≥0∞) < P n ω} ≤ ε

/-- Auxiliary colony marks do not change the spatial contact tail estimates
when the spatial projection has the prescribed marginal law. -/
theorem ContactsGrowLinearly.pullback {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {P : ℕ → Ξ → ℝ≥0∞} {π : Ω → Ξ}
    (h : ContactsGrowLinearly ν P) (hP : ∀ n, Measurable (P n))
    (hπ : MeasurePreserving π μ ν) : ContactsGrowLinearly μ (fun n z ↦ P n (π z)) := by
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := h ε hε
  refine ⟨K, hK, fun n ↦ ?_⟩
  let T := {x | ((K * (n+1) : ℕ) : ℝ≥0∞) < P n x}
  have hm : MeasurableSet T := measurableSet_lt measurable_const (hP n)
  change μ (π ⁻¹' T) ≤ ε
  rw [← Measure.map_apply hπ.measurable hm, hπ.map_eq]
  exact hbound n

/-- Probabilistic properties of the successful disjoint three-step blocks
constructed before Proposition 5.6. Pairwise independence suffices. -/
structure SuccessfulBlocks (μ : Measure Ω) (S : ℕ → Set Ω) : Prop where
  measurableSet : ∀ m, MeasurableSet (S m)
  indep : Pairwise (fun i j ↦ IndepFun ((S i).indicator (1 : Ω → ℝ))
    ((S j).indicator (1 : Ω → ℝ)) μ)
  ident : ∀ i, IdentDistrib ((S i).indicator (1 : Ω → ℝ))
    ((S 0).indicator (1 : Ω → ℝ)) μ μ
  positive : 0 < μ (S 0)

def successfulContactSum (S : ℕ → Set Ω) (P : ℕ → Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' m, (S m).indicator (fun z ↦ (P (3*m+1) z)⁻¹) ω

omit [MeasurableSpace Ω] in
/-- Use one different free-ray edge per success. Each cut-edge-to-contact
injection supplies the displayed cardinal comparison. -/
theorem successfulContactSum_le_cutSum (S : ℕ → Set Ω) (P : ℕ → Ω → ℝ≥0∞)
    (ω : Ω) (cutSize : ℕ → ℕ) (f : {m : ℕ // ω ∈ S m} ↪ ℕ)
    (hcut : ∀ i, (cutSize (f i) : ℝ≥0∞) ≤ P (3*i.val+1) ω) :
    successfulContactSum S P ω ≤ ∑' i, (cutSize i : ℝ≥0∞)⁻¹ := by
  let T := {m : ℕ | ω ∈ S m}
  calc
    successfulContactSum S P ω = ∑' i : T, (P (3*i.val+1) ω)⁻¹ := by
      rw [_root_.tsum_subtype T (fun i ↦ (P (3*i+1) ω)⁻¹)]
      apply tsum_congr
      intro i
      by_cases hi : ω ∈ S i <;> simp [T, hi]
    _ ≤ ∑' i : T, (cutSize (f i) : ℝ≥0∞)⁻¹ :=
      ENNReal.tsum_le_tsum (fun i ↦ ENNReal.inv_le_inv.2 (hcut i))
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective f.injective
      (fun j ↦ (cutSize j : ℝ≥0∞)⁻¹)

/-- Sum over the `N` block experiments indexed by `N, …, 2N-1`. -/
def blockSum (a : ℕ → ℝ) (N : ℕ) := ∑ j ∈ range N, a (N+j)

def blockMean (a : ℕ → ℝ) (N : ℕ) := blockSum a N / N

private theorem tendsto_double : Tendsto (fun N : ℕ ↦ N+N) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_add_right n n) tendsto_id

private theorem blockMean_tendsto {a : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, a j) / n) atTop (𝓝 c)) :
    Tendsto (blockMean a) atTop (𝓝 c) := by
  have h' := ((h.comp tendsto_double).const_mul 2).sub h
  rw [show (2 : ℝ)*c-c = c by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change 2 * ((∑ j ∈ range (N+N), a j) / ↑(N+N)) -
    (∑ j ∈ range N, a j) / N = blockSum a N / N
  rw [sum_range_add, Nat.cast_add]
  unfold blockSum
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

private theorem blockSum_tendsto_zero {a : ℕ → ℝ} (h : Summable a) :
    Tendsto (blockSum a) atTop (𝓝 0) := by
  have h' := ((h.tendsto_sum_tsum_nat).comp tendsto_double).sub (h.tendsto_sum_tsum_nat)
  unfold blockSum
  simpa [Function.comp_def, sum_range_add] using h'

private def badEvent (P : ℕ → Ω → ℝ≥0∞) (K i : ℕ) : Set Ω :=
  {ω | ((K * ((3*i+1)+1) : ℕ) : ℝ≥0∞) < P (3*i+1) ω}

private def badMean (P : ℕ → Ω → ℝ≥0∞) (K N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (blockMean (fun i ↦ (badEvent P K i).indicator (1 : Ω → ℝ) ω) N)

private theorem measurableSet_badEvent (P : ℕ → Ω → ℝ≥0∞) (hP : ∀ n, Measurable (P n))
    (K i : ℕ) : MeasurableSet (badEvent P K i) :=
  measurableSet_lt measurable_const (hP _)

private theorem measurable_badMean (P : ℕ → Ω → ℝ≥0∞) (hP : ∀ n, Measurable (P n))
    (K N : ℕ) : Measurable (badMean P K N) := by
  unfold badMean blockMean blockSum
  apply Measurable.ennreal_ofReal
  exact (Finset.measurable_sum _ (fun i _ ↦
    measurable_one.indicator (measurableSet_badEvent P hP K (N+i)))).div_const _

private theorem integral_badMean_le (μ : Measure Ω) (P : ℕ → Ω → ℝ≥0∞)
    (hP : ∀ n, Measurable (P n)) {K N : ℕ} {ε : ℝ≥0∞} (hN : 0 < N)
    (hbound : ∀ n, μ {ω | ((K * (n+1) : ℕ) : ℝ≥0∞) < P n ω} ≤ ε) :
    (∫⁻ ω, badMean P K N ω ∂μ) ≤ ε := by
  have hrep (ω : Ω) : badMean P K N ω =
      (∑ j ∈ range N, (badEvent P K (N+j)).indicator (1 : Ω → ℝ≥0∞) ω) *
        (N : ℝ≥0∞)⁻¹ := by
    unfold badMean blockMean blockSum
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg, div_eq_mul_inv]
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : ω ∈ badEvent P K (N+j) <;> simp [hj]
    · intro j _
      by_cases hj : ω ∈ badEvent P K (N+j) <;> simp [hj]
  simp_rw [hrep]
  rw [lintegral_mul_const' _ _ (by simp [hN.ne']),
    lintegral_finsetSum _ (fun i _ ↦ measurable_one.indicator (measurableSet_badEvent P hP K _))]
  simp_rw [lintegral_indicator_one (measurableSet_badEvent P hP K _)]
  calc
    _ ≤ (∑ _j ∈ range N, ε) * (N : ℝ≥0∞)⁻¹ :=
      mul_le_mul_left (Finset.sum_le_sum (fun i _ ↦ hbound _)) _
    _ = ε := by
      simp [nsmul_eq_mul, mul_comm (N : ℝ≥0∞) ε, ENNReal.mul_inv_cancel_right, hN.ne']

omit [MeasurableSpace Ω] in
/-- On finite-sum samples the frequency of successful experiments with at
most `K(1+n)` contacts tends to zero. The unnormalised reciprocal sum on
`[N,2N)` tends to zero, and a good success costs at least `1/(6KN)`. -/
private theorem half_density_le_liminf_bad
    (S : ℕ → Set Ω) (P : ℕ → Ω → ℝ≥0∞) (ω : Ω) (K : ℕ) {c : ℝ} (hc : 0 < c)
    (hS : Tendsto (blockMean (fun i ↦ (S i).indicator (1 : Ω → ℝ) ω)) atTop (𝓝 c))
    (hfin : successfulContactSum S P ω ≠ ∞) :
    ENNReal.ofReal (c/2) ≤ liminf (fun N ↦ badMean P K N ω) atTop := by
  let a (i : ℕ) := (S i).indicator (fun z ↦ (P (3*i+1) z)⁻¹) ω
  have hfinite : ∑' i, a i ≠ ∞ := hfin
  have htail := blockSum_tendsto_zero (ENNReal.summable_toReal hfinite)
  have hlim : Tendsto (fun N ↦ blockMean (fun i ↦ (S i).indicator (1 : Ω → ℝ) ω) N -
      (6*(K : ℝ)) * blockSum (fun i ↦ (a i).toReal) N) atTop (𝓝 c) := by
    simpa using hS.sub (htail.const_mul (6*(K : ℝ)))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_const_lt (u := c/2) (by linarith)]
    with N hN hlarge
  have hNs : (0 : ℝ) < N := by exact_mod_cast hN
  have hpoint (j : ℕ) (hj : j ∈ range N) :
      (S (N+j)).indicator (1 : Ω → ℝ) ω ≤
      (badEvent P K (N+j)).indicator (1 : Ω → ℝ) ω + (6*(K : ℝ)*N)*(a (N+j)).toReal := by
    have hnon : 0 ≤ (6*(K : ℝ)*N)*(a (N+j)).toReal := by positivity
    by_cases hs : ω ∈ S (N+j) <;> by_cases hb : ω ∈ badEvent P K (N+j)
    all_goals simp [hs, hb]
    all_goals try linarith
    have hb' : P (3*(N+j)+1) ω ≤ ((K*((3*(N+j)+1)+1) : ℕ) : ℝ≥0∞) := le_of_not_gt hb
    have hp : P (3*(N+j)+1) ω ≠ 0 := by
      intro hz
      have := ENNReal.ne_top_of_tsum_ne_top hfinite (N+j)
      simp [a, hs, hz] at this
    have hboundFinite := ENNReal.natCast_ne_top (K * (3*(N+j)+1+1))
    have hpr := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hboundFinite hb')
    have hr := ENNReal.toReal_mono hboundFinite hb'
    have hj' := mem_range.mp hj
    have hindex : 3*(N+j)+1+1 ≤ 6*N := by omega
    have hnat := Nat.mul_le_mul_left K hindex
    have hreal : (P (3*(N+j)+1) ω).toReal ≤ 6*(K : ℝ)*N := by
      simp only [ENNReal.toReal_natCast] at hr
      apply hr.trans
      push_cast
      have := (show ((K * (3*(N+j)+1+1) : ℕ) : ℝ) ≤ ((K * (6*N) : ℕ) : ℝ) by
        exact_mod_cast hnat)
      push_cast at this
      linarith
    simpa [a, hs, div_eq_mul_inv] using (one_le_div hpr).2 hreal
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  apply ENNReal.ofReal_le_ofReal
  apply le_trans hlarge.le
  unfold blockMean blockSum
  apply (le_div_iff₀ hNs).2
  rw [sub_mul, div_mul_cancel₀ _ hNs.ne']
  linarith only [hsum]

/-- Uniform tightness of the contact ratios and the positive-density block
experiments imply divergence almost surely. Fatou bounds the probability of
a finite series without a mixing or independence assumption on contacts. -/
theorem successfulContactSum_top_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Set Ω) (P : ℕ → Ω → ℝ≥0∞) (hS : SuccessfulBlocks μ S)
    (hP : ∀ n, Measurable (P n)) (htight : ContactsGrowLinearly μ P) :
    ∀ᵐ ω ∂μ, successfulContactSum S P ω = ∞ := by
  let c : ℝ := (μ (S 0)).toReal
  have hc : 0 < c := ENNReal.toReal_pos hS.positive.ne' (measure_ne_top _ _)
  have hslln := strong_law_ae_real (fun i ↦ (S i).indicator (1 : Ω → ℝ))
    ((integrable_const (1 : ℝ)).indicator (hS.measurableSet 0)) hS.indep hS.ident
  rw [integral_indicator_one (hS.measurableSet 0)] at hslln
  let E := {ω | successfulContactSum S P ω ≠ ∞}
  have hE : MeasurableSet E := by
    apply MeasurableSet.compl
    apply measurableSet_eq_fun _ measurable_const
    exact Measurable.tsum fun i ↦ (hP (3*i+1)).inv.indicator (hS.measurableSet i)
  have hf : ENNReal.ofReal (c/2) * μ E = 0 := by
    apply le_antisymm _ (zero_le)
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    obtain ⟨K, _, hK⟩ := htight ε hε
    calc
      _ = ∫⁻ ω, E.indicator (fun _ ↦ ENNReal.ofReal (c/2)) ω ∂μ :=
        (lintegral_indicator_const hE _).symm
      _ ≤ ∫⁻ ω, liminf (fun N ↦ badMean P K N ω) atTop ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hslln] with ω hω
        by_cases he : ω ∈ E
        · rw [Set.indicator_of_mem he]
          exact half_density_le_liminf_bad S P ω K hc (blockMean_tendsto hω) he
        · simp [Set.indicator_of_notMem he]
      _ ≤ liminf (fun N ↦ ∫⁻ ω, badMean P K N ω ∂μ) atTop :=
        lintegral_liminf_le (fun N ↦ measurable_badMean P hP K N)
      _ ≤ ε := liminf_le_of_frequently_le' <|
        ((eventually_gt_atTop (0 : ℕ)).mono (fun N hN ↦ integral_badMean_le μ P hP hN hK)).frequently
  exact ae_iff.mpr ((mul_eq_zero.mp hf).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))

end BRW.Recurrence
