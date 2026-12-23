module

public import BRW.SimplifiedConditionalFlow
import all BRW.SimplifiedDisplacement

@[expose] public section

/-! The transition probabilities of the common random displacement in §5.3.
The bounds are uniform in the observation, including heights zero and one. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Five
open private height_le_cap height_le_dist from BRW.SimplifiedDisplacement

/-- Spatial scale s(x)=1+h(x) used in the displaced-flow estimates. -/
def shiftScale (D : Observations 5) (x : Site 5) : ℝ := 1 + shiftHeight D x

/-- The height is Lipschitz on every lattice cube of integer radius. -/
theorem height_le_add_dist (D : Observations 5) {x y : Site 5} (k : ℕ) (hk : dist x y ≤ k) :
    shiftHeight D x ≤ shiftHeight D y + k := by
  have htri (u : Site 5) : dist x u ≤ dist y u + k := by linarith [dist_triangle x y u]
  have hy := Nat.sInf_mem (Set.insert_nonempty (heightCap y) ((fun u : Site 5 ↦ ⌊dist y u⌋₊) '' missingEndpoints D))
  change shiftHeight D y ∈ _ at hy
  rcases hy with h | ⟨u,hu,h⟩
  · rw [h]
    apply (height_le_cap D x).trans
    unfold heightCap
    rw [← Nat.floor_add_natCast (Real.rpow_nonneg dist_nonneg _)]
    apply Nat.floor_mono
    have hpow : (k:ℝ)^(shiftPower.value) ≤ k := by
      cases k with
      | zero => simp [Real.zero_rpow shiftPower.pos.ne']
      | succ n => exact Real.rpow_le_self_of_one_le (by norm_cast; omega) shiftPower.lt_one.le
    exact (Real.rpow_le_rpow dist_nonneg (htri 0) shiftPower.pos.le).trans
      ((Real.rpow_add_le_add_rpow dist_nonneg (Nat.cast_nonneg k) shiftPower.pos.le
        shiftPower.lt_one.le).trans (add_le_add le_rfl hpow))
  · rw [← h,← Nat.floor_add_natCast dist_nonneg]
    exact (height_le_dist D x hu).trans (Nat.floor_mono (htri u))

/-- A crossing gives comparable scales and both input endpoints in the
five-scale cube of the output. -/
theorem routed_scales (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1)
    {x y z : Site 5} {i : Fin 5} (hxy : dist x y ≤ 1)
    (h : routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0) :
    shiftScale D z ≤ 4 * shiftScale D x ∧ dist z x ≤ 4 * shiftScale D z ∧ dist z y ≤ 5 * shiftScale D z := by
  have hdist := routedCrossing_near D hZ hxy h
  let k := ⌈dist x z⌉₊
  have hk : dist x z ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < dist x z + 1 := Nat.ceil_lt_add_one dist_nonneg
  have h₁ : (shiftHeight D z : ℝ) ≤ shiftHeight D x + (k:ℝ) := by
    exact_mod_cast height_le_add_dist D k (dist_comm x z ▸ hk : dist z x ≤ k)
  have h₂ : (shiftHeight D x : ℝ) ≤ shiftHeight D z + (k:ℝ) := by exact_mod_cast height_le_add_dist D k hk
  dsimp only [shiftScale]
  have hz : 0 ≤ (shiftHeight D z : ℝ) := by positivity
  have hx : 0 ≤ (shiftHeight D x : ℝ) := by positivity
  constructor
  · linarith
  · rw [dist_comm z x]
    constructor <;> linarith [dist_triangle z x y,dist_comm z x]

/-- The same coordinate of the shared shift has offsets differing by at most
one at neighbouring sites. -/
theorem offset_le_add_one (D : Observations 5) {x y : Site 5} (hd : dist x y ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    ⌊(shiftHeight D x : ℝ)*u/4⌋ ≤ ⌊(shiftHeight D y : ℝ)*u/4⌋ + 1 := by
  rw [← Int.floor_add_one]
  apply Int.floor_mono
  have h : (shiftHeight D x : ℝ) ≤ (shiftHeight D y : ℝ)+1 := by exact_mod_cast height_le_add_one D hd
  linarith [mul_le_mul_of_nonneg_right h hu.1,hu.2]

/-- Two shifted endpoints of a nearest-neighbour input have sup distance at most two. -/
theorem dist_shifted_pair (D : Observations 5) {Z : Fin 5 → ℝ} (hZ : ∀ j, Z j ∈ Set.Ico 0 1)
    {x y : Site 5} (hd : dist x y ≤ 1) : dist (shiftedSite D Z x) (shiftedSite D Z y) ≤ 2 := by
  apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  have hab := (dist_le_pi_dist x y i).trans hd
  rw [Int.dist_eq'] at hab ⊢
  have hxy : |x i-y i| ≤ (1:ℤ) := by exact_mod_cast hab
  have hl := offset_le_add_one D hd (hZ i)
  have hr := offset_le_add_one D (x := y) (y := x) (by rwa [dist_comm]) (hZ i)
  have hout : |shiftedSite D Z x i-shiftedSite D Z y i| ≤ (2:ℤ) := by
    simp only [shiftedSite,abs_le] at hxy ⊢
    constructor <;> omega
  exact_mod_cast hout

/-- Probability that the canonical route for one physical bond uses one
specified positive output bond. -/
def routeUse (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) : ℝ≥0∞ :=
  shiftLaw {Z | routedCrossing (shiftedSite D Z (bondEnds b).1) (shiftedSite D Z (bondEnds b).2) z i ≠ 0}

/-- A nonzero use probability has an admissible witness even though the
support test only uses a single common uniform vector. -/
theorem exists_shift_of_use (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5) (h : routeUse D b z i ≠ 0) :
    ∃ Z, (∀ j, Z j ∈ Set.Ico 0 1) ∧ routedCrossing (shiftedSite D Z (bondEnds b).1)
      (shiftedSite D Z (bondEnds b).2) z i ≠ 0 := by
  by_contra! hn
  exact h (mem_ae_iff.mp (shiftLaw_mem_cube.mono fun Z hZ ↦ hn Z hZ))

/-- Uniform column-entry estimate T(f,b') ≤ C s(z)⁻⁵, also at height zero. -/
theorem routeUse_le_scale (D : Observations 5) (b : Bond) (z : Site 5) (i : Fin 5)
    (hb : dist (bondEnds b).1 (bondEnds b).2 ≤ 1) :
    routeUse D b z i ≤ ENNReal.ofReal (5^5 * (32 / shiftScale D z)^5) := by
  let x := (bondEnds b).1
  let y := (bondEnds b).2
  by_cases hu : routeUse D b z i = 0
  · simp [hu]
  obtain ⟨Z,hZ,hcross⟩ := exists_shift_of_use D b z i hu
  have hs := (routed_scales D hZ hb hcross).1
  have hpos : 0 < shiftScale D z := by unfold shiftScale; positivity
  by_cases hh : 0 < shiftHeight D x
  · let Q := latticeCube z 2
    have hsub : ∀ᵐ Z ∂shiftLaw, routedCrossing (shiftedSite D Z x) (shiftedSite D Z y) z i ≠ 0 →
        shiftedSite D Z x ∈ Q := by
      filter_upwards [shiftLaw_mem_cube] with Z hZ h
      apply (mem_latticeCube_iff_dist_le z _ (by norm_num)).mpr
      rw [dist_comm]
      exact routedCrossing_dist h (by simp) (dist_shifted_pair D hZ hb)
    have hdom : routeUse D b z i ≤ ∑ v ∈ Q, shiftLaw {Z | shiftedSite D Z x = v} := by
      apply (measure_mono_ae (t := ⋃ v ∈ Q, {Z | shiftedSite D Z x = v}) (hsub.mono fun Z hZ hh ↦ ?_)).trans
        (measure_biUnion_finset_le _ _)
      exact Set.mem_iUnion₂.mpr ⟨_,hZ hh,rfl⟩
    have hc := card_latticeCube_le z (r := 2) (by norm_num)
    have ha : 4/(shiftHeight D x : ℝ) ≤ 32/shiftScale D z := by
      have h₁ : (1:ℝ) ≤ shiftHeight D x := by exact_mod_cast hh
      apply (div_le_div_iff₀ (by linarith) hpos).mpr
      change shiftScale D z ≤ 4*(1+(shiftHeight D x : ℝ)) at hs
      linarith
    refine hdom.trans ((sum_le_sum (fun v _ ↦ shiftedSite_atom_le D x v hh)).trans ?_)
    rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
    norm_num [Q] at hc ⊢; exact hc
  · have hz : shiftHeight D x = 0 := Nat.eq_zero_of_not_pos hh
    change shiftScale D z ≤ 4*(1+(shiftHeight D x : ℝ)) at hs
    simp only [hz,Nat.cast_zero,add_zero,mul_one] at hs
    have ht : 1 ≤ 32/shiftScale D z := (le_div_iff₀ hpos).mpr (by linarith)
    apply (measure_mono (μ := shiftLaw) (Set.subset_univ _) |>.trans_eq (measure_univ : shiftLaw Set.univ = 1)).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hpow : 1 ≤ (32 / shiftScale D z)^5 := one_le_pow₀ ht
    linarith

end BRW.Simplified
