module

public import BRW.SimplifiedShellEstimate
import all BRW.ProofShellEstimate

@[expose] public section

/-! Unconditional mean resistance of the five-dimensional Kesten trace.
The logarithmic missing-bond estimate proved by the random-sign argument
also suffices for this conclusion when applied to the common-displacement
flow. Its shell estimate has one more logarithm than Proposition 5.3. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified
open Five
open private log_cube_radius_le from BRW.ProofShellEstimate

/-- The logarithmic missing-bond estimate gives a shell exception of
probability O(R⁻³⁰) at threshold O(log(R) sqrt(log R)). -/
theorem shellHole_probability_log (p : CriticalOffspring) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ R : ℝ, 4 ≤ R →
      spatialLaw p 5 (shellHoleEvent R (A*Real.log R*Real.sqrt (Real.log R))) ≤
        ENNReal.ofReal (D*(R^30)⁻¹) := by
  obtain ⟨B,hB,h⟩ := emptyBondOccupation_unconditional
    (emptyBondOccupation_of_zhuVisit (zhuVisitBondDeficit_proved p))
  let A := 123*B
  let D := 5^5*2*21^5*10*B
  refine ⟨A,D,by dsimp [A]; positivity,by dsimp [D]; positivity,fun R hr ↦ ?_⟩
  have hp : 0 < R := by linarith
  have hl : 1/2 ≤ Real.log R := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    have hR := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (by linarith : 2 ≤ R)
    norm_num at h2; linarith
  have hlog : 0 ≤ Real.log R := by linarith
  have hdec : Real.exp (-(41*Real.log R)) = (R^41)⁻¹ := by
    rw [Real.exp_neg,show (41:ℝ) = ((41:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hp]
  apply (shellHole_union p R _ (B*(R^41)⁻¹) (by linarith) (by positivity) ?_).trans_eq
  · congr 1; dsimp [D]; field_simp
  · intro z k hk hkr x hx y hy ha
    let r : ℝ := 5*k
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hrad : r ≤ 60*R := by dsimp [r]; linarith
    have hs : Real.sqrt (Real.log (2*r)) ≤ 3*Real.sqrt (Real.log R) := by
      have hlog2 : 0 ≤ Real.log (2*r) := Real.log_nonneg (by linarith)
      nlinarith [Real.sq_sqrt hlog2,Real.sq_sqrt hlog,Real.sqrt_nonneg (Real.log R),
        Real.sqrt_nonneg (Real.log (2*r)),log_cube_radius_le (by linarith) hr1 hrad]
    have hdom : holeEvent z x y r (A*Real.log R*Real.sqrt (Real.log R)) ⊆
        largeOccupationAtMissingBond B 0 z x y r (41*Real.log R) := by
      rintro ω ⟨hm,hv⟩
      refine ⟨hm,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)) hv⟩
      calc
        _ ≤ B*r^3*(3*Real.sqrt (Real.log R))*(41*Real.log R) := by gcongr
        _ = _ := by dsimp [A]; ring
    rw [← hdec]
    exact (measure_mono hdom).trans (h 0 z x y r _ hr1 (by linarith) ha hx hy)

/-- The common-displacement flow has an unconditional dyadic shell bound
O(R⁻¹ᐟ⁴ log³ R) using the proved exterior-energy and logarithmic occupation
estimates. -/
theorem shell_energy_log_cube (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^3) := by
  obtain ⟨K,hK,hn⟩ := exists_cutIntensity_reffree p
  obtain ⟨A,D,hA,hD,hP⟩ := shellHole_probability_log p
  apply shell_energy_of_rare_events p _ 3 (A := (125*A)^2) (by positivity) hD hP _ hK hn
    (maxOutsideCurrent_of_visits p hK hn)
  intro R hr
  have h := Real.sq_sqrt (Real.log_nonneg (by linarith : 1 ≤ R))
  rw [mul_pow,mul_pow,h]; ring_nf
  exact le_rfl

/-- The whole common-displacement unit flow has finite expected positive-bond
energy. The origin is covered by the finite-core moment bound. -/
theorem mean_displaced_energy_lt_top (p : CriticalOffspring) :
    (∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p) < ⊤ := by
  obtain ⟨C,_,hs⟩ := shell_energy_log_cube p
  let a := (2:ℝ)^(-(1:ℝ)/4)
  have ha : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < a by dsimp [a]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hsum : Summable (fun n : ℕ ↦ C*(((2:ℝ)^n)^(-(1:ℝ)/4))*(Real.log ((2:ℝ)^n))^3) := by
    apply ((summable_pow_mul_geometric_of_norm_lt_one 3 ha).mul_left (C*(Real.log 2)^3)).congr
    intro n
    have he : ((2:ℝ)^n)^(-(1:ℝ)/4) = a^n := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
    rw [he,Real.log_pow]; ring
  let K := conditionalSpineFlow p
  let Q := latticeCube (0 : Site 5) 2
  let S (n : ℕ) := shellSites ((2:ℝ)^(n+1))
  have hm (T : Finset (Site 5)) : Measurable (fun t ↦ energyAt T (K t)) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun x _ ↦
      ENNReal.measurable_ofReal.comp ((stronglyMeasurable_condExp.mono measurable_shiftObservation.comap_le).measurable.pow_const 2)
  have hdom t : latticeFlowEnergy (K t) ≤ energyAt Q (K t) + ∑' n : ℕ, energyAt (S n) (K t) := by
    calc
      _ ≤ ∑ i : Fin 5, ((∑ x ∈ Q, ENNReal.ofReal ((K t x i)^2)) +
          ∑' n : ℕ, ∑ x ∈ S n, ENNReal.ofReal ((K t x i)^2)) := sum_le_sum fun i _ ↦ sum_le_core_add_shells _
      _ = _ := by rw [sum_add_distrib]; simp only [energyAt,Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  apply (lintegral_mono hdom).trans_lt
  rw [lintegral_add_left (hm Q),lintegral_tsum (f := fun n t ↦ energyAt (S n) (K t)) (fun n ↦ (hm (S n)).aemeasurable)]
  exact ENNReal.add_lt_top.mpr ⟨conditionalSpineFlow_core_energy p Q,
    (ENNReal.tsum_le_tsum (fun n ↦ hs (n+1) (Nat.le_add_left 1 n))).trans_lt
      (((summable_nat_add_iff 1).mpr hsum).tsum_ofReal_lt_top)⟩

/-- The five-dimensional mean effective resistance assertion on line 113
of the main manuscript, on the original spatial Kesten law. -/
theorem mean_traceResistance_lt_top (p : CriticalOffspring) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) < ⊤ :=
  (mean_traceResistance_le p).trans_lt (mean_displaced_energy_lt_top p)

/-- Almost sure transience on the original five-dimensional tree follows from
the unconditional log-cubed estimate for the common-displacement unit flow. -/
theorem transience_of_log_cube (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 :=
  (resistance_and_transience_of_mean_energy p (mean_displaced_energy_lt_top p)).2

end BRW.Simplified
