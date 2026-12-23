module

public import BRW.SimplifiedExteriorLaw
public import BRW.SimplifiedHoleShell
public import BRW.SimplifiedExceptionalEnergy

@[expose] public section

/-! Proposition 5.3 and the final five-dimensional comparison, given exactly
the missing-bond tail in Lemma 5.2 and the candidate energy in Corollary 4.3. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified

open Cut Five
section Scale
variable [shiftPower : ShiftExponent]

/-- The large and small sites partition the whole positive-bond shell,
including sites of scale exactly equal to the cutoff. -/
theorem shell_energy_split (p : CriticalOffspring) (R : ℝ) (t : ShiftSample) :
    energyAt (shellSites R) (conditionalSpineFlow p t) = largeShellEnergy p R t +
      energyAt (smallShiftSites (shiftObservation t) R) (conditionalSpineFlow p t) := by
  unfold energyAt smallShiftSites largeShellEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl; intro z _
  by_cases h : shellShiftScale R ≤ shiftScale (shiftObservation t) z <;> simp [h,lt_iff_not_ge]

/-- The three contributions to the shell energy for every real R ≥ 4.
The exceptional probability and the unshifted exterior energy each occur
on their original probability space. -/
theorem shell_energy_scale_parts (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ R a : ℝ, 4 ≤ R →
      let m := shellShiftScale R
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (U*R^5*m^4) * ((spatialLaw p 5) (shellHoleEvent R a))^(1/(2:ℝ)) +
        ENNReal.ofReal (V*(R^2/m^3)) +
        ENNReal.ofReal (6*320*(5^5*32^5)*(125*a)^2*m) *
          ∫⁻ D, maxOutsideEnergy D (current K D) (R/3) ∂observationLaw p := by
  obtain ⟨U,hU,hbad⟩ := shell_energy_on_event
  obtain ⟨V,hV,hbig⟩ := largeShellEnergy_scale
  refine ⟨U,V,hU,hV,fun R a hr ↦ ?_⟩
  let μ := shiftExperiment p
  let A := (fun t : ShiftSample ↦ t.1.1) ⁻¹' shellHoleEvent R a
  let E (t : ShiftSample) := energyAt (shellSites R) (conditionalSpineFlow p t)
  let X (t : ShiftSample) := maxOutsideEnergy (shiftObservation t) (current K (shiftObservation t)) (R/3)
  let c := ENNReal.ofReal (6*320*(5^5*32^5)*(125*a)^2*shellShiftScale R)
  have hA : MeasurableSet A := (shiftExperiment_tree p).measurable (measurableSet_shellHoleEvent R a)
  have hP : μ A = spatialLaw p 5 (shellHoleEvent R a) :=
    (shiftExperiment_tree p).measure_preimage (measurableSet_shellHoleEvent R a).nullMeasurableSet
  have hL : Measurable (largeShellEnergy p R) := Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun z _ ↦
    Measurable.ite (measurableSet_le measurable_const (measurable_const.add
      ((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp ((measurable_shiftHeight z).comp measurable_shiftObservation))))
      (ENNReal.measurable_ofReal.comp ((stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable.pow_const 2)) measurable_const
  have hgood : ∀ᵐ t ∂μ.restrict Aᶜ, E t ≤ largeShellEnergy p R t + c*X t := by
    filter_upwards [ae_restrict_mem hA.compl,ae_restrict_of_ae (smallSite_occupation p),
      ae_restrict_of_ae (smallShell_good_energy p hK hn)] with t ht ho hg
    rw [show E t = _ from shell_energy_split p R t]
    exact add_le_add_right (hg R _ hr (sq_nonneg _) (ho R a (by linarith) ht)) _
  have hsmall := (lintegral_mono_ae hgood).trans (setLIntegral_le_lintegral _ _)
  rw [lintegral_add_left hL,lintegral_const_mul' c _ ENNReal.ofReal_ne_top] at hsmall
  have hparts := add_le_add (hbad p R (by linarith) A hA) (hsmall.trans (add_le_add
    (hbig p R (by linarith)) (le_refl _)))
  change (shiftExperiment p) A = _ at hP
  dsimp only [μ,X] at hparts
  rw [hP,mean_maxOutsideEnergy_shift p hK hn] at hparts
  rw [← lintegral_add_compl E hA]
  simpa only [← add_assoc] using hparts

end Scale

/-- The three contributions to the shell energy for every real R ≥ 4.
The exceptional probability and the unshifted exterior energy each occur
on their original probability space. -/
theorem shell_energy_three_parts (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ R a : ℝ, 4 ≤ R →
      let m := shellShiftScale R
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (U*R^5*m^4) * ((spatialLaw p 5) (shellHoleEvent R a))^(1/(2:ℝ)) +
        ENNReal.ofReal (V*R^(-(1:ℝ)/4)) +
        ENNReal.ofReal (6*320*(5^5*32^5)*(125*a)^2*m) *
          ∫⁻ D, maxOutsideEnergy D (current K D) (R/3) ∂observationLaw p := by
  obtain ⟨U,V,hU,hV,h⟩ := shell_energy_scale_parts p hK hn
  refine ⟨U,V,hU,hV,fun R a hr ↦ ?_⟩
  exact (h R a hr).trans (add_le_add_left (add_le_add_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (largeScale_rate (by linarith : 2 ≤ R)) hV.le)) _) _)

/-- A simultaneous exceptional probability O(R⁻³⁰) and a bound on the
squared occupation threshold give the corresponding logarithmic power
for the expected shell energy of the very same displaced flow. -/
theorem shell_energy_of_rare_events (p : CriticalOffspring) (a : ℝ → ℝ) (j : ℕ) {A D : ℝ}
    (hA : 0 < A) (hD : 0 < D)
    (hP : ∀ R : ℝ, 4 ≤ R → spatialLaw p 5 (shellHoleEvent R (a R)) ≤ ENNReal.ofReal (D*(R^30)⁻¹))
    (ha : ∀ R : ℝ, 4 ≤ R → (125*a R)^2 ≤ A*(Real.log R)^j)
    {K : CutIntensity} (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K)
    (hout : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (B/(1+s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^j) := by
  obtain ⟨U,V,hU,hV,hparts⟩ := shell_energy_three_parts p hK hn
  obtain ⟨B,hB,hout⟩ := hout
  let L : ℝ := 6*320*(5^5*32^5)*A
  let C := 16*U*Real.sqrt D+V+6*L*B
  let E (R : ℝ) := ∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p
  let g (R : ℝ) := R^(-(1:ℝ)/4)*(Real.log R)^j
  have hbase : E 2 < ⊤ := conditionalSpineFlow_core_energy p _
  have hg2 : 0 < g 2 := by dsimp [g]; positivity
  have hC : 0 < C := by dsimp [C,L]; positivity
  let C' := C+(E 2).toReal/g 2
  have hC' : C ≤ C' := le_add_of_nonneg_right (by positivity)
  refine ⟨C',hC.trans_le hC',fun k hk ↦ ?_⟩
  let R := (2:ℝ)^k
  change E R ≤ ENNReal.ofReal (C'*R^(-(1:ℝ)/4)*(Real.log R)^j)
  rw [mul_assoc]
  change E R ≤ ENNReal.ofReal (C'*g R)
  by_cases hk1 : k=1
  · subst k
    change E ((2:ℝ)^1) ≤ _; simp only [pow_one,R]
    rw [← ENNReal.ofReal_toReal hbase.ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C']
    rw [add_mul,div_mul_cancel₀ _ hg2.ne']
    exact le_add_of_nonneg_left (mul_nonneg hC.le hg2.le)
  have hR : 4 ≤ R := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ k)
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  let m := shellShiftScale R
  let q := R^(-(1:ℝ)/4)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hlog : 1 ≤ Real.log R := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    have h4 := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) (by nlinarith : (2:ℝ)^2 ≤ R)
    rw [Real.log_pow] at h4; norm_num at h2 h4; linarith
  have hqg : q ≤ g R := le_mul_of_one_le_right hq (one_le_pow₀ hlog)
  have hm0 : 0 ≤ m := (zero_le_one.trans (shellShiftScale_bounds h1).1)
  have hmr := (shellShiftScale_bounds h1).2.1
  have hm' : m ≤ 2 * R^((3:ℝ)/4) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ R^((3:ℝ)/4))
    change (⌈R^((3:ℝ)/4)⌉₊ : ℝ) ≤ _
    linarith [Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 3/4)]
  have hfrac : m/(1+R/3) ≤ 6*q := by
    apply (div_le_iff₀ (by linarith)).mpr
    have he : q * R = R^((3:ℝ)/4) := by
      rw [show q*R = R^(-(1:ℝ)/4)*R^(1:ℝ) by simp [q],← Real.rpow_add hp]; norm_num
    nlinarith only [hm',he,hq]
  have hprob := ENNReal.rpow_le_rpow (hP R hR) (by norm_num : (0:ℝ) ≤ 1/2)
  have hsq : ENNReal.ofReal (D*(R^30)⁻¹)^(1/(2:ℝ)) = ENNReal.ofReal (Real.sqrt D/(R^15)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_mul hD.le,
      Real.sqrt_inv,show R^30=(R^15)^2 by ring,Real.sqrt_sq (by positivity),div_eq_mul_inv]
  rw [hsq] at hprob
  apply (hparts R (a R) hR).trans
  apply (add_le_add (add_le_add (mul_le_mul_right hprob _) (le_refl _))
    (mul_le_mul_right (hout _ (by positivity : 0 ≤ R/3)) _)).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbad : U*R^5*m^4*(Real.sqrt D/R^15) ≤ (16*U*Real.sqrt D)*g R := by
    calc
      _ ≤ U*R^5*(2*R)^4*(Real.sqrt D/R^15) := by gcongr
      _ = (16*U*Real.sqrt D)*(R^6)⁻¹ := by field_simp; norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ hqg
        rw [← Real.rpow_natCast R 6,← Real.rpow_neg hp.le]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hsmall : (6*320*(5^5*32^5)*(125*a R)^2*m)*(B/(1+R/3)) ≤ (6*L*B)*g R := by
    calc
      _ ≤ (6*320*(5^5*32^5)*(A*(Real.log R)^j)*m)*(B/(1+R/3)) := by gcongr; exact ha R hR
      _ = (L*B*(Real.log R)^j)*(m/(1+R/3)) := by dsimp [L]; ring
      _ ≤ (L*B*(Real.log R)^j)*(6*q) := mul_le_mul_of_nonneg_left hfrac (by dsimp [L]; positivity)
      _ = _ := by dsimp [g,q]; ring
  apply le_trans _ (mul_le_mul_of_nonneg_right hC' (hq.trans hqg))
  calc
    _ ≤ (16*U*Real.sqrt D)*g R + V*g R + (6*L*B)*g R :=
      add_le_add (add_le_add hbad (mul_le_mul_of_nonneg_left hqg hV.le)) hsmall
    _ = C*g R := by dsimp [C]; ring

/-- The dyadic estimate of Proposition 5.3 follows from the exact
no-logarithm missing-bond estimate and the strict maximum-endpoint exterior
energy estimate for the normalized disintegration of the observed spine. -/
theorem shell_energy_of_hole_and_exterior (p : CriticalOffspring) (hh : MissingBondTail p)
    {K : CutIntensity} (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K)
    (hout : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (B/(1+s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^2) := by
  obtain ⟨A,D,hA,hD,hP⟩ := shellHole_probability p hh
  apply shell_energy_of_rare_events p (fun R ↦ A*Real.log R) 2 (A := (125*A)^2) (by positivity) hD
    (fun R hr ↦ hP R (by linarith)) _ hK hn hout
  intro R _; exact le_of_eq (by ring)

/-- Lemma 5.2 and Corollary 4.3 imply both five-dimensional conclusions
under the original law via the common-displacement unit flow. -/
theorem resistance_and_transience_of_hole_and_exterior (p : CriticalOffspring) (hh : MissingBondTail p)
    {K : CutIntensity} (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K)
    (hout : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
      (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (B/(1+s))) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) < ⊤ ∧ ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨C,_,h⟩ := shell_energy_of_hole_and_exterior p hh hK hn hout
  exact resistance_and_transience_of_shell p C (fun {k} hk ↦ h k hk)

end BRW.Simplified

namespace BRW
open Simplified Five Cut

/-- Assembly of Theorem 1.1 from the main manuscript's Lemma 5.2 and
Corollary 4.3 for the actual spine, together with the shared high-dimensional
recurrence theorem. Both five-dimensional estimates are explicit inputs. -/
theorem main_of_simplified_estimates (hh : ∀ p, MissingBondTail p)
    (hout : ∀ (p : CriticalOffspring) (K : CutIntensity), RepresentsCutIntensity p (observationLaw p) K →
      RootNormalized (observationLaw p) K → ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 0 ≤ s →
        (∫⁻ D, maxOutsideEnergy D (current K D) s ∂observationLaw p) ≤ ENNReal.ofReal (B/(1+s))) :
    MainTheoremStatement := by
  refine ⟨fun p ↦ ?_,fun p d _ hd ↦ recurrence_unconditional p d hd⟩
  obtain ⟨K,hK,hn⟩ := exists_cutIntensity_reffree p
  exact (resistance_and_transience_of_hole_and_exterior p (hh p) hK hn (hout p K hK hn)).2

end BRW
