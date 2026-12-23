module

public import BRW.ProofContactsGrowLinearly
public import BRW.CubeSum
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! Block contacts in §6.3. The spatial test includes coincident sites and
every displacement of lattice graph norm at most three. One height cutoff
controls all the near-side bushes for the entire block. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Simplified
variable {d : ℕ}

open BRW (InBushAt bushSize generationBound pathAddress cubic heatConstant DepthIndices inverseLinear
  tallRootSide)
open private measurable_inBushAt bushSize_eq_tsum measurable_bushSize bushSize_pair_mean meanAtDepth_le
  pathAddress_length displacement_mass srwMass_le_cubic cubic_tsum_le inverseLinear_sum_le
  tallRootSide_mass_le from BRW.ProofContactsGrowLinearly

def near (u v : List ℕ) (δ : StepField d) : Prop :=
  graphNorm (position 0 δ v - position 0 δ u) ≤ 3

private theorem measurable_near (u v : List ℕ) : MeasurableSet {δ : StepField d | near u v δ} :=
  ((measurable_position 0 v).sub (measurable_position 0 u))
    (Set.to_countable {x : Site d | graphNorm x ≤ 3}).measurableSet

def offsets (d : ℕ) : Finset (Site d) := latticeCube 0 3

private theorem mem_offsets {v : Site d} (hv : graphNorm v ≤ 3) : v ∈ offsets d := by
  apply (mem_latticeCube_iff_dist_le _ _ (by norm_num : (0:ℝ) ≤ 3)).mpr
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 3)).mpr
  intro i
  have hc : (v i).natAbs ≤ 3 :=
    (single_le_sum (f := fun j ↦ (v j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hv
  simp only [Int.dist_eq', Pi.zero_apply, zero_sub, abs_neg, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast hc

def heatFactor (d : ℕ) : ℝ≥0∞ := (offsets d).card * heatConstant d

private theorem near_mass [NeZero d] (hd : 6 ≤ d) (g : KestenSample)
    {i j h k : ℕ} (hij : i < j) {w z : List ℕ} (hw : InBushAt g i h w) (hz : InBushAt g j k z) :
    edgeStepLaw d {δ | near w z δ} ≤ heatFactor d * cubic (h+(j-i)+k) := by
  obtain ⟨hlenw, hw⟩ := hw
  obtain ⟨hlenz, hz⟩ := hz
  have hp : spine g (i+1) <+: z := (spine_prefix g hij).trans hz.2.1
  obtain ⟨u, rfl⟩ := hw.2.1
  obtain ⟨v, rfl⟩ := (spine_prefix g hij.le).trans hz.2.1
  let r := spine g i
  have hdis (a : Fin u.length) (b : Fin v.length) : pathAddress r u a ≠ pathAddress r v b := by
    intro he
    have hv : pathAddress r v b <+: r ++ v := (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
    have hpre : spine g (i+1) <+: pathAddress r v b := by
      apply List.prefix_of_prefix_length_le hp hv
      rw [length_spine, pathAddress_length]
      simp [r]
    rw [← he] at hpre
    exact hw.2.2 (hpre.trans ((List.prefix_append_right_inj _).mpr (List.take_prefix _ _)))
  have hlen : u.length + v.length = h+(j-i)+k := by
    simp only [List.length_append, length_spine] at hlenw hlenz
    omega
  let Δ (δ : StepField d) := position 0 δ (r ++ v) - position 0 δ (r ++ u)
  calc
    _ ≤ edgeStepLaw d (⋃ t : ↥(offsets d), {δ | Δ δ = t.val}) := by
      apply measure_mono
      intro δ ha
      exact Set.mem_iUnion.mpr ⟨⟨Δ δ, mem_offsets ha⟩, rfl⟩
    _ ≤ ∑ t : ↥(offsets d), edgeStepLaw d {δ | Δ δ = t.val} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _t : ↥(offsets d), heatConstant d * cubic (h+(j-i)+k) := by
      apply sum_le_sum
      intro t _
      rw [show edgeStepLaw d {δ | Δ δ = t.val} = srwMass (u.length+v.length) 0 t.val from
        displacement_mass r u v hdis t.val, hlen]
      exact srwMass_le_cubic hd (by omega) _
    _ = _ := by simp [heatFactor, nsmul_eq_mul, mul_assoc]

def pairAt (i j h k : ℕ) (w : List ℕ × List ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  if InBushAt ω.1 i h w.1 ∧ InBushAt ω.1 j k w.2 ∧ near w.1 w.2 ω.2 then 1 else 0

private theorem measurable_pairAt (i j h k : ℕ) (w : List ℕ × List ℕ) :
    Measurable (pairAt (d := d) i j h k w) :=
  Measurable.ite ((measurable_fst (measurable_inBushAt i h w.1)).inter
    ((measurable_fst (measurable_inBushAt j k w.2)).inter (measurable_snd (measurable_near _ _))))
    measurable_const measurable_const

def atDepth (i j h k : ℕ) (ω : SpatialSample d) : ℝ≥0∞ := ∑' w, pairAt i j h k w ω

private theorem measurable_atDepth (i j h k : ℕ) : Measurable (atDepth (d := d) i j h k) :=
  Measurable.tsum (measurable_pairAt i j h k)

def depthFactor (p : CriticalOffspring) (d : ℕ) : ℝ≥0∞ :=
  heatFactor d * (generationBound p * generationBound p)

private theorem mean_atDepth [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) {i j : ℕ}
    (hij : i < j) (h k : ℕ) :
    (∫⁻ ω, atDepth i j h k ω ∂spatialLaw p d) ≤ depthFactor p d * cubic (h+(j-i)+k) := by
  let C := heatFactor d * cubic (h+(j-i)+k)
  have hg (g : KestenSample) :
      (∫⁻ δ, atDepth i j h k (g,δ) ∂edgeStepLaw d) ≤ C * (bushSize i h g * bushSize j k g) := by
    let B (i h : ℕ) (w : List ℕ) : ℝ≥0∞ := if InBushAt g i h w then 1 else 0
    have hm (w : List ℕ × List ℕ) : Measurable (fun δ : StepField d ↦ pairAt i j h k w (g,δ)) :=
      (measurable_pairAt i j h k w).comp measurable_prodMk_left
    unfold atDepth
    rw [lintegral_tsum (fun w ↦ (hm w).aemeasurable),
      bushSize_eq_tsum g i h, bushSize_eq_tsum g j k]
    calc
      _ ≤ ∑' w : List ℕ × List ℕ, C * (B i h w.1 * B j k w.2) := by
        apply ENNReal.tsum_le_tsum
        intro w
        by_cases hw : InBushAt g i h w.1 <;> by_cases hz : InBushAt g j k w.2 <;>
          simp only [pairAt, B, hw, hz, true_and, false_and, and_false, ite_true, ite_false,
            mul_one, mul_zero, lintegral_zero, le_refl]
        have he := lintegral_indicator_one (μ := edgeStepLaw d) (measurable_near w.1 w.2)
        simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq] at he
        rw [he]
        exact near_mass hd g hij hw hz
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        rfl
  rw [spatialLaw, lintegral_prod _ (measurable_atDepth i j h k).aemeasurable]
  refine (lintegral_mono hg).trans ?_
  have hm : Measurable (fun g ↦ bushSize i h g * bushSize j k g) :=
    (measurable_bushSize i h).mul (measurable_bushSize j k)
  rw [lintegral_const_mul _ hm,
    bushSize_pair_mean p hij.ne]
  calc
    _ ≤ C * (generationBound p * generationBound p) :=
      mul_le_mul_right (mul_le_mul' (meanAtDepth_le p h) (meanAtDepth_le p k)) _
    _ = _ := by unfold C depthFactor; ring

/-- Ordered pairs across the cut with lattice graph distance at most three.
Each particle occurs in its unique bush at its unique depth. -/
def blockContactCount (n : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' a : Fin (n+1), ∑' h : ℕ, ∑' b : ℕ, ∑' k : ℕ, atDepth (n-a.val) (n+1+b) h k ω

def truncated (n L : ℕ) (ω : SpatialSample d) : ℝ≥0∞ :=
  ∑' a : DepthIndices n L, atDepth (n-a.1.val) (n+1+a.2.2.1) a.2.1.val a.2.2.2 ω

private theorem measurable_truncated (n L : ℕ) : Measurable (truncated (d := d) n L) :=
  Measurable.tsum fun _ ↦ measurable_atDepth _ _ _ _

private theorem mean_truncated [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) (n L : ℕ) :
    (∫⁻ ω, truncated n L ω ∂spatialLaw p d) ≤
      3 * depthFactor p d * ((n+L+1 : ℕ) : ℝ≥0∞) := by
  unfold truncated
  rw [lintegral_tsum fun _ ↦ (measurable_atDepth _ _ _ _).aemeasurable]
  calc
    _ ≤ ∑' a : DepthIndices n L, depthFactor p d * cubic (a.1.val+a.2.1.val+a.2.2.1+a.2.2.2+1) := by
      apply ENNReal.tsum_le_tsum
      intro a
      have ha := a.1.isLt
      have hdif : a.2.1.val + (n+1+a.2.2.1-(n-a.1.val)) + a.2.2.2 =
          a.1.val+a.2.1.val+a.2.2.1+a.2.2.2+1 := by omega
      rw [← hdif]
      exact mean_atDepth hd p (by omega) _ _
    _ = depthFactor p d * (∑' a : Fin (n+1), ∑' h : Fin (L+1), ∑' b : ℕ, ∑' k : ℕ,
        cubic (a.val+h.val+b+k+1)) := by
      rw [ENNReal.tsum_mul_left]
      simp only [ENNReal.tsum_prod']
    _ ≤ depthFactor p d * (∑' a : Fin (n+1), ∑' h : Fin (L+1), 3 * inverseLinear (a.val+h.val)) :=
      mul_le_mul_right (ENNReal.tsum_le_tsum fun _ ↦ ENNReal.tsum_le_tsum fun _ ↦ cubic_tsum_le _) _
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [← mul_assoc, mul_comm (depthFactor p d) 3]
      exact mul_le_mul_right (inverseLinear_sum_le n L) _

private theorem eq_truncated_of_no_tall {n L m : ℕ} (hn : n ≤ m) (ω : SpatialSample d)
    (hg : ω ∉ tallRootSide m L) : blockContactCount n ω = truncated n L ω := by
  unfold truncated blockContactCount
  simp only [ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  apply (Function.Injective.tsum_eq (f := fun h : ℕ ↦ ∑' b : ℕ, ∑' k : ℕ, atDepth
    (n-a.val) (n+1+b) h k ω) (g := fun v : Fin (L+1) ↦ v.val) Fin.val_injective ?_).symm
  intro h hh
  by_contra hnrange
  apply hh
  have hL : L < h := by
    by_contra! hbad
    exact hnrange ⟨⟨h, by omega⟩, rfl⟩
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  apply ENNReal.tsum_eq_zero.mpr
  intro w
  apply ite_eq_right
  rintro ⟨⟨hw, hmem⟩, _⟩
  have hlt : n-a.val+L < w.1.length := by omega
  exact hg (Set.mem_iUnion.mpr ⟨⟨n-a.val, by omega⟩, ⟨w.1, hmem, hlt⟩⟩)

/-- The integer-threshold estimate before choosing a tightness cutoff. -/
theorem contacts_in_block_nat [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ A : ℕ, 0 < A → ∀ N : ℕ, 0 < N →
      spatialLaw p d {ω | (↑(A*A) : ℝ≥0∞) * (N : ℝ≥0∞)^2 <
        ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤ D / (A : ℝ≥0∞) := by
  obtain ⟨H, hH, hheight⟩ := athreyaNeyHeightTail_proved p
  let C := 3 * depthFactor p d
  have hfin : 2 * p.variance * H + 3*C ≠ ⊤ := by
    have hv : p.variance ≠ ⊤ := p.variance_lt_top.ne
    have hg : generationBound p ≠ ⊤ := by simp [generationBound, hv]
    have hf : heatFactor d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hc : C ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hf (ENNReal.mul_ne_top hg hg))
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hv) hH.ne,
      ENNReal.mul_ne_top (by simp) hc⟩
  refine ⟨_,hfin, fun A hA N hN ↦ ?_⟩
  let L := A*N
  let m := 2*N-1
  let F (ω : SpatialSample d) := ∑ j : Fin N, truncated (N+j.val) L ω
  let a : ℝ≥0∞ := A
  let v : ℝ≥0∞ := N
  have ha0 : a ≠ 0 := by dsimp [a]; exact_mod_cast hA.ne'
  have hv0 : v ≠ 0 := by dsimp [v]; exact_mod_cast hN.ne'
  have haf : a ≠ ⊤ := ENNReal.natCast_ne_top _
  have hvf : v ≠ ⊤ := ENNReal.natCast_ne_top _
  have hm : m+1 = 2*N := by dsimp [m]; omega
  have hbad : spatialLaw p d (tallRootSide m L) ≤ (2*p.variance*H)/a := by
    refine (tallRootSide_mass_le p d m L).trans ?_
    rw [hm]
    calc
      _ ≤ ((2*N : ℕ) : ℝ≥0∞) * (p.variance * (H / (L : ℝ≥0∞))) :=
        mul_le_mul_right (mul_le_mul_right (hheight L (Nat.mul_pos hA hN)) _) _
      _ = ((2*p.variance*H) * v)/(a*v) := by simp [L, a, v, div_eq_mul_inv]; ring
      _ = _ := ENNReal.mul_div_mul_right _ _ hv0 hvf
  have ht : (∫⁻ ω, F ω ∂spatialLaw p d) ≤ (3*C) * a * v^2 := by
    rw [show (∫⁻ ω, F ω ∂spatialLaw p d) = ∑ j : Fin N,
      ∫⁻ ω, truncated (N+j.val) L ω ∂spatialLaw p d from
      lintegral_finsetSum _ fun j _ ↦ measurable_truncated (N+j.val) L]
    calc
      _ ≤ ∑ _j : Fin N, C * ((3*(A*N) : ℕ) : ℝ≥0∞) := by
        apply sum_le_sum
        intro j _
        refine (mean_truncated hd p _ L).trans (mul_le_mul_right ?_ _)
        have hj := j.isLt
        have hn' := Nat.le_mul_of_pos_left N hA
        exact_mod_cast (show N+j.val+L+1 ≤ 3*(A*N) by dsimp [L]; omega)
      _ = _ := by simp [a, v, nsmul_eq_mul]; ring
  let s := (a*a) * v^2
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero ha0 ha0) (pow_ne_zero _ hv0)
  have hsf : s ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top haf haf) (ENNReal.pow_ne_top hvf)
  have hmark : spatialLaw p d {ω | s ≤ F ω} ≤ (3*C)/a := by
    refine (meas_ge_le_lintegral_div (Finset.measurable_sum _ (fun j _ ↦
      measurable_truncated (N+j.val) L)).aemeasurable hs hsf).trans ?_
    refine (ENNReal.div_le_div_right ht s).trans_eq ?_
    change (3*C*a*v^2)/(a*a*v^2) = _
    rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hv0) (ENNReal.pow_ne_top hvf),
      ENNReal.mul_div_mul_right _ _ ha0 haf]
  have hcover : {ω | (↑(A*A) : ℝ≥0∞) * (N : ℝ≥0∞)^2 < ∑ j : Fin N, blockContactCount (N+j.val) ω}
      ⊆ tallRootSide m L ∪ {ω | s ≤ F ω} := by
    intro ω hω
    by_cases hg : ω ∈ tallRootSide m L
    · exact Or.inl hg
    · right
      have he (j : Fin N) := eq_truncated_of_no_tall (n := N+j.val) (by dsimp [m]; have := j.isLt; omega) ω hg
      change (↑(A*A) : ℝ≥0∞) * (N : ℝ≥0∞)^2 < ∑ j : Fin N, blockContactCount (N+j.val) ω at hω
      simpa only [Set.mem_ofPred_eq, F, s, a, v, Nat.cast_mul, he] using le_of_lt hω
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add hbad hmark).trans ?_))
  rw [ENNReal.div_add_div_same]

/-- Lemma 6.3. Uniform tightness of N⁻² ∑_{N ≤ n < 2N} P_n, expressed
with the threshold multiplied by N² for positive integer N. -/
theorem contacts_in_block [NeZero d] (hd : 6 ≤ d) (p : CriticalOffspring) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      spatialLaw p d {ω | (K : ℝ≥0∞) * (N : ℝ≥0∞)^2 <
        ∑ j : Fin N, blockContactCount (N+j.val) ω} ≤ ε := by
  obtain ⟨D,hfin,hD⟩ := contacts_in_block_nat hd p
  intro ε hε
  obtain ⟨A, hA, ha⟩ := ENNReal.exists_nat_pos_mul_gt hε.ne' hfin
  refine ⟨A*A, by positivity, fun N hN ↦ ?_⟩
  have ha0 : (A : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.ne'
  have haf : (A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (hD A hA N hN).trans ?_
  exact (ENNReal.div_le_iff ha0 haf).mpr (ha.le.trans_eq (mul_comm _ _))

end BRW.Simplified
