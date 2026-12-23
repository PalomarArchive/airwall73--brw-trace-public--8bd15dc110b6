module

public import BRW.FiveDimensionalEstimates
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! Proposition `prop:outside` implies Lemma `lem:weighted5` on a
probability space carrying the observed candidate graph and its current.
The near part needs only local finiteness, with no moment hypothesis.
The outer law can include both the spatial tree and its auxiliary randomness. -/

noncomputable section

open MeasureTheory LatticeProb
open scoped ENNReal BigOperators Classical

namespace BRW.Five

def edgeEnergy (D : Observations 5) (J : Candidate D → ℝ) (e : Candidate D) : ℝ≥0∞ :=
  ENNReal.ofReal (J e ^ 2 / conductance D e)

/-- Tail in equation (cutenergy), with strict radial cutoff. -/
def outsideEnergy (D : Observations 5) (J : Candidate D → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑' e : Candidate D, if s < rho (project e) then edgeEnergy D J e else 0

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The annealed bound of Proposition `prop:outside`. -/
def OutsideEstimate (μ : Measure Ω) (D : Ω → Observations 5)
    (J : (x : Ω) → Candidate (D x) → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
    (∫⁻ x, outsideEnergy (D x) (J x) s ∂μ) ≤ ENNReal.ofReal (C / (1 + s))

/-- Candidate edges meeting the unit neighborhood relevant to the inner term. -/
def FiniteCore (D : Observations 5) : Prop :=
  {e : Candidate D | rho (project e) < 1}.Finite

private theorem zero_of_dist_lt_one (x : Site 5) (h : dist x 0 < 1) : x = 0 := by
  ext i
  have hi := (dist_le_pi_dist x (0 : Site 5) i).trans_lt h
  simp only [Pi.zero_apply, Int.dist_eq', sub_zero] at hi
  have hz : |x i| < (1 : ℤ) := by exact_mod_cast hi
  change x i = 0
  exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))

private theorem mem_neighbors_of_adj {x z : Site 5} (h : (lattice 5).Adj x z) :
    z ∈ nbrFinset x := by
  obtain ⟨i, hi | hi⟩ := h
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩

private theorem near_bond_at_zero {x v : Site 5}
    (ha : (lattice 5).Adj x v) (hr : min (dist x 0) (dist v 0) < 1) :
    ∃ z ∈ nbrFinset (0 : Site 5), s(x,v) = s(0,z) := by
  rcases min_lt_iff.mp hr with hx | hv
  · have h := zero_of_dist_lt_one x hx
    subst x
    exact ⟨v, mem_neighbors_of_adj ha, rfl⟩
  · have h := zero_of_dist_lt_one v hv
    subst v
    exact ⟨x, mem_neighbors_of_adj ha.symm, Sym2.eq_swap⟩

private theorem finiteCore_of_finite_fibers (D : Observations 5)
    (hf : ∀ b, (D.edgesOn b).Finite)
    (ha : ∀ e : Candidate D, (lattice 5).Adj (bondEnds (project e)).1 (bondEnds (project e)).2) :
    FiniteCore D := by
  have hb (b : Bond) : {e : Candidate D | project e = b}.Finite := by
    have hpre : (Subtype.val ⁻¹' D.edgesOn b : Set (Candidate D)).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn (hf b)
    exact hpre.subset (fun e he ↦ ⟨e.property,he⟩)
  have hu := (nbrFinset (0 : Site 5)).finite_toSet.biUnion (fun z _ ↦ hb s(0,z))
  apply hu.subset
  intro e he
  obtain ⟨z, hz, hz'⟩ := near_bond_at_zero (ha e) he
  exact Set.mem_biUnion (Finset.mem_coe.mpr hz) ((bondEnds_mk _).symm.trans hz')

/-- The core consists of the finite draws over the ten bonds incident to
zero. This holds for every draw on a spatial tree. -/
theorem observeDraw_finiteCore {T : Set (List ℕ)} {y : Site 5} {δ : StepField 5}
    (hr : [] ∈ T) (f : TreeNames T) (M : BondDraw T (position y δ)) :
    FiniteCore (observeDraw (position y δ) hr f M) := by
  apply finiteCore_of_finite_fibers
  · intro b
    rw [observeDraw_edgesOn]
    exact Finset.finite_toSet _
  intro e
  have ha : (lattice 5).Adj e.val.1.site e.val.1.toward := by
    obtain ⟨p, _, hp⟩ := e.property
    rw [← hp]
    exact p.1.site_adj_toward y δ
  have hends : s((bondEnds (project e)).1, (bondEnds (project e)).2) =
      s(e.val.1.site, e.val.1.toward) := bondEnds_mk (project e)
  rcases Sym2.eq_iff.mp hends with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · rwa [hx, hz]
  · rw [hx, hz]; exact ha.symm

def outsideScale (k : ℕ) : ℝ := (2 : ℝ) ^ k / 2

def shellWeight (k : ℕ) : ℝ :=
  (3 : ℝ) ^ ((19 : ℝ) / 20) * ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ k

def ratio : ℝ := (2 : ℝ) ^ ((19 : ℝ) / 20) / 2

private theorem ratio_lt_one : ‖ratio‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < ratio by unfold ratio; positivity)]
  unfold ratio
  apply (div_lt_iff₀ (by norm_num : 0 < (2 : ℝ))).2
  simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2 : ℝ))
    (by norm_num : (19 : ℝ) / 20 < 1))

private theorem shellWeight_bound (b : Bond) (k : ℕ) (hk : rho b < (2 : ℝ) ^ (k+1)) :
    weight b ≤ shellWeight k := by
  have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hbase : 1 + rho b ≤ 3 * (2 : ℝ) ^ k := by rw [pow_succ] at hk; linarith
  have hρ : 0 ≤ rho b := le_min dist_nonneg dist_nonneg
  unfold weight shellWeight
  calc
    _ ≤ (3 * (2 : ℝ) ^ k) ^ ((19 : ℝ) / 20) :=
      Real.rpow_le_rpow (by linarith) hbase (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul
          (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num)]

private theorem shell_mean_bound (k : ℕ) (C : ℝ) (hC : 0 < C) :
    shellWeight k * (C / (1 + outsideScale k)) ≤
      ((3 : ℝ) ^ ((19 : ℝ) / 20) * 2 * C) * ratio ^ k := by
  have hs : 0 < outsideScale k := by unfold outsideScale; positivity
  calc
    _ ≤ shellWeight k * (C / outsideScale k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le hs (by linarith))
        (by unfold shellWeight; positivity)
    _ = _ := by unfold outsideScale ratio shellWeight; rw [div_pow]; ring

private theorem weighted_of_dyadic (D : Observations 5) (J : Candidate D → ℝ)
    (hcore : FiniteCore D) (hfar : (∑' k, ENNReal.ofReal (shellWeight k) *
      outsideEnergy D J (outsideScale k)) < ∞) : WeightedCurrent D J := by
  let u (e : Candidate D) := weight (project e) * J e ^ 2 / conductance D e
  have hn (e : Candidate D) : 0 ≤ u e := by
    have hρ : 0 ≤ rho (project e) := le_min dist_nonneg dist_nonneg
    unfold u weight conductance
    positivity
  let inside (e : Candidate D) : ℝ≥0∞ := if rho (project e) < 1 then ENNReal.ofReal (u e) else 0
  let layer (k : ℕ) (e : Candidate D) : ℝ≥0∞ := ENNReal.ofReal (shellWeight k) *
    (if outsideScale k < rho (project e) then edgeEnergy D J e else 0)
  have cover (e : Candidate D) : ENNReal.ofReal (u e) ≤ inside e + ∑' k, layer k e := by
    by_cases hl : rho (project e) < 1
    · simp [inside, hl]
    · rw [show inside e = 0 by simp [inside, hl], zero_add]
      obtain ⟨k, hlow, hhigh⟩ := exists_nat_pow_near (le_of_not_gt hl) (by norm_num : 1 < (2 : ℝ))
      have hstep : outsideScale k < rho (project e) := by
        unfold outsideScale
        have hp : 0 < (2 : ℝ) ^ k := by positivity
        linarith
      apply le_trans _ (ENNReal.le_tsum k)
      dsimp only [layer]
      rw [ite_eq_left hstep, edgeEnergy,
        ← ENNReal.ofReal_mul (show 0 ≤ shellWeight k by unfold shellWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [u]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (shellWeight_bound _ _ hhigh)
        (div_nonneg (sq_nonneg _) (show 0 ≤ conductance D e by unfold conductance; positivity))
  have hinside : (∑' e, inside e) < ∞ := by
    rw [tsum_eq_sum (s := hcore.toFinset) (fun e he ↦ by
      have hz : ¬rho (project e) < 1 := fun hr ↦ he (hcore.mem_toFinset.mpr hr)
      simp [inside, hz])]
    exact ENNReal.sum_lt_top.mpr fun e _ ↦ by unfold inside; split <;> finiteness
  have hlayer : ∑' e, ∑' k, layer k e =
      ∑' k, ENNReal.ofReal (shellWeight k) * outsideEnergy D J (outsideScale k) := by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun k ↦ ENNReal.tsum_mul_left
  have hfull : (∑' e, ENNReal.ofReal (u e)) < ∞ := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum cover)
    rw [ENNReal.tsum_add, hlayer]
    exact ENNReal.add_lt_top.mpr ⟨hinside, hfar⟩
  refine ⟨(∑' e, ENNReal.ofReal (u e)).toReal + 1, by positivity, ?_⟩
  intro F
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (ENNReal.ofReal_le_iff_le_toReal hfull.ne).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hn e)]
  exact ENNReal.sum_le_tsum F

/-- The dyadic tail comparison in Lemma `lem:weighted5`. Tonelli is
applied only to the countably many tail-energy random variables. -/
theorem weightedCurrent_ae_of_outside (μ : Measure Ω) (D : Ω → Observations 5)
    (J : (x : Ω) → Candidate (D x) → ℝ) (hout : OutsideEstimate μ D J)
    (hmeas : ∀ k, AEMeasurable (fun x ↦ outsideEnergy (D x) (J x) (outsideScale k)) μ) :
    ∀ᵐ x ∂μ, FiniteCore (D x) → WeightedCurrent (D x) (J x) := by
  obtain ⟨C, hC, htail⟩ := hout
  let X (k : ℕ) (x : Ω) := ENNReal.ofReal (shellWeight k) * outsideEnergy (D x) (J x) (outsideScale k)
  let M := (3 : ℝ) ^ ((19 : ℝ) / 20) * 2 * C
  have hm (k : ℕ) : AEMeasurable (X k) μ := aemeasurable_const.mul (hmeas k)
  have hint (k : ℕ) : (∫⁻ x, X k x ∂μ) ≤ ENNReal.ofReal (M * ratio ^ k) := by
    unfold X
    rw [lintegral_const_mul'' _ (hmeas k)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (htail (outsideScale k) (by unfold outsideScale; positivity)) (zero_le : 0 ≤ ENNReal.ofReal (shellWeight k)))
    rw [← ENNReal.ofReal_mul (show 0 ≤ shellWeight k by unfold shellWeight; positivity)]
    exact ENNReal.ofReal_le_ofReal (shell_mean_bound k C hC)
  have hsum : Summable (fun k : ℕ ↦ M * ratio ^ k) := (summable_geometric_of_norm_lt_one ratio_lt_one).mul_left M
  have hf : (∫⁻ x, ∑' k, X k x ∂μ) < ∞ := by
    rw [lintegral_tsum hm]
    exact (ENNReal.tsum_le_tsum hint).trans_lt hsum.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf.ne] with x hfin hinner
  exact weighted_of_dyadic (D x) (J x) hinner hfin

end BRW.Five
