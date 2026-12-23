module

public import BRW.MergedEndpointEnergy
public import BRW.SimplifiedMain

@[expose] public section

/-! Proposition 6.3 for every exponent and every real radius. All three
terms use the same random path, with one displacement vector. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Cut Five
variable [power : ShiftExponent]

def shellMean (p : CriticalOffspring) (R : ℝ) :=
  ∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p

def balance (R : ℝ) :=
  R^2/(shellShiftScale R)^3 + shellShiftScale R * (Real.log R)^2/R

omit power in
theorem scale_absorb {R m : ℝ} (hr : 1 ≤ R) (hm : 1 ≤ m) (hle : m ≤ 2*R) :
    (R^6)⁻¹ ≤ 8*(R^2/m^3) := by
  have hp := zero_lt_one.trans_le hr
  have hm' := zero_lt_one.trans_le hm
  have h : m^3 ≤ 8*R^8 := by
    calc
      _ ≤ (2*R)^3 := pow_le_pow_left₀ hm'.le hle _
      _ = 8*R^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by norm_num)
  field_simp
  linarith only [h]

theorem shell_large (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 ≤ R → shellMean p R ≤ ENNReal.ofReal (C*balance R) := by
  obtain ⟨B,hB,hstrict⟩ := Star.endpoint_energy p
  have hK := Star.represents p
  have hn := Star.normalized p
  obtain ⟨U,V,hU,hV,hparts⟩ := shell_energy_scale_parts p hK hn
  obtain ⟨A,D,hA,hD,hP⟩ := shellHole_probability p (missingBondTail p)
  let L : ℝ := 6*320*(5^5*32^5)*(125*A)^2
  have hL : 0 < L := by dsimp [L]; positivity
  let C := 128*U*Real.sqrt D+V+3*L*B
  refine ⟨C,by dsimp [C]; positivity,fun R hR ↦ ?_⟩
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  let m := shellShiftScale R
  obtain ⟨hm,hmr,_⟩ := shellShiftScale_bounds h1
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hprob := ENNReal.rpow_le_rpow (hP R (by linarith)) (by norm_num : (0:ℝ) ≤ 1/2)
  have hsq : ENNReal.ofReal (D*(R^30)⁻¹)^(1/(2:ℝ)) = ENNReal.ofReal (Real.sqrt D/(R^15)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
      Real.sqrt_mul hD.le,Real.sqrt_inv,show R^30=(R^15)^2 by ring,Real.sqrt_sq (by positivity),div_eq_mul_inv]
  rw [hsq] at hprob
  obtain ⟨hco,hout⟩ := hstrict (R/3) (by positivity)
  apply (hparts R (A*Real.log R) hR).trans
  apply (add_le_add (add_le_add (mul_le_mul_right hprob _) (le_refl _))
    (mul_le_mul_right (hco.trans hout) _)).trans
  change ENNReal.ofReal (U*R^5*m^4) * _ + ENNReal.ofReal (V*(R^2/m^3)) +
    ENNReal.ofReal (6*320*(5^5*32^5)*(125*(A*Real.log R))^2*m) * _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let X := R^2/m^3
  let Y := m*(Real.log R)^2/R
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hbad : U*R^5*m^4*(Real.sqrt D/R^15) ≤ 128*U*Real.sqrt D*X := by
    calc
      _ ≤ U*R^5*(2*R)^4*(Real.sqrt D/R^15) := by gcongr
      _ = 16*U*Real.sqrt D*(R^6)⁻¹ := by field_simp; norm_num
      _ ≤ 16*U*Real.sqrt D*(8*X) :=
        mul_le_mul_of_nonneg_left (scale_absorb h1 hm hmr) (by positivity)
      _ = _ := by ring
  have hsmall : (6*320*(5^5*32^5)*(125*(A*Real.log R))^2*m)*(B/(1+R/3)) ≤ 3*L*B*Y := by
    calc
      _ ≤ (6*320*(5^5*32^5)*(125*(A*Real.log R))^2*m)*(B/(R/3)) := by gcongr; linarith
      _ = _ := by dsimp [L,Y]; ring
  calc
    _ ≤ 128*U*Real.sqrt D*X+V*X+3*L*B*Y := add_le_add (add_le_add hbad le_rfl) hsmall
    _ ≤ 128*U*Real.sqrt D*(X+Y)+V*(X+Y)+3*L*B*(X+Y) := by
      gcongr <;> first | exact le_add_of_nonneg_right hY | exact le_add_of_nonneg_left hX
    _ = _ := by change _ = C*(X+Y); dsimp [C]; ring

theorem shell_small (p : CriticalOffspring) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → R < 4 →
      shellMean p R ≤ ENNReal.ofReal (C*balance R) := by
  let Q := latticeCube (0 : Site 5) 8
  let F := ∫⁻ t, energyAt Q (conditionalSpineFlow p t) ∂shiftExperiment p
  have hf : F < ⊤ := conditionalSpineFlow_core_energy p Q
  refine ⟨F.toReal*32,by positivity,fun R hR h4 ↦ ?_⟩
  have hs : shellSites R ⊆ Q := by
    intro z hz
    apply (mem_latticeCube_iff_dist_le _ _ (by norm_num)).mpr
    rw [dist_comm]
    linarith [(mem_filter.mp hz).2.2]
  have he : shellMean p R ≤ F := by
    apply lintegral_mono
    intro t
    exact sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ zero_le
  have hp : 0 < R := by linarith
  let m := shellShiftScale R
  obtain ⟨hm,hmr,_⟩ := shellShiftScale_bounds (by linarith : 1 ≤ R)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hl : 1 ≤ 32*balance R := by
    have h : m^3 ≤ 32*R^2 := by
      calc
        _ ≤ (2*R)^3 := pow_le_pow_left₀ hm'.le hmr 3
        _ = (8*R)*R^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc
      _ ≤ 32*(R^2/m^3) := by rw [← mul_div_assoc,one_le_div (by positivity)]; exact h
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (show 0 ≤ m*(Real.log R)^2/R by positivity)) (by norm_num)
  refine he.trans ?_
  nth_rw 1 [← ENNReal.ofReal_toReal hf.ne]
  rw [mul_assoc]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg hl)

theorem shell_balance (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      shellMean p R ≤ ENNReal.ofReal (C*balance R) := by
  obtain ⟨C,hC,h⟩ := shell_large p
  obtain ⟨B,hB,h'⟩ := shell_small p
  refine ⟨max C B,hC.trans_le (le_max_left ..),fun R hr ↦ ?_⟩
  have hm := (shellShiftScale_bounds (by linarith : 1 ≤ R)).1
  have hp : 0 ≤ balance R := by
    have h₁ := zero_lt_one.trans_le hm
    have h₂ : 0 < R := by linarith
    unfold balance
    positivity
  rcases le_or_gt 4 R with hR|hR
  · exact (h R hR).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) hp))
  · exact (h' R hr hR).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hp))

omit power in
/-- Every gamma in the open unit interval, with the identical gamma
in the definition of the conditional flow and the ceiling. -/
theorem energy_in_shell (p : CriticalOffspring) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      let m : ℝ := ⌈R^γ⌉₊
      (∫⁻ t, energyAt (shellSites R) (@conditionalSpineFlow ⟨γ,hγ,hγ'⟩ p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C*(R^2/m^3 + m*(Real.log R)^2/R)) :=
  @shell_balance ⟨γ,hγ,hγ'⟩ p

end BRW.Merged
