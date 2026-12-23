module

public import BRW.SimplifiedForestTail
public import BRW.SimplifiedKestenHole
public import BRW.SimplifiedExteriorCore

@[expose] public section

/-! The simplified manuscript's no-logarithm missing-bond bound, its
log-squared shell estimate for the actual displaced unit flow, and Theorem 1.1.
The exterior current estimate used here is the visit-cut proof of Corollary 4.3. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Simplified

/-- Lemma 5.2 for the whole five-dimensional Kesten tree, including its spine. -/
theorem missingBondTail (p : CriticalOffspring) : MissingBondTail p :=
  missingBondTail_of_forest p (forestHoleTail p)

/-- Proposition 5.3 for the conditional current of the common displacement.
The square of the logarithm is obtained from the exponential tail in Lemma 5.2. -/
theorem shell_energy_log_sq (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → let R := (2:ℝ)^k
      (∫⁻ t, energyAt (shellSites R) (conditionalSpineFlow p t) ∂shiftExperiment p) ≤
        ENNReal.ofReal (C * R^(-(1:ℝ)/4) * (Real.log R)^2) := by
  obtain ⟨K,hK,hn⟩ := exists_cutIntensity_reffree p
  exact shell_energy_of_hole_and_exterior p (missingBondTail p) hK hn (maxOutsideCurrent_of_finite_core p hK hn)

/-- Finite mean resistance and almost sure transience on the original Kesten
trace follow by summing the log-squared shell estimate and applying Thomson's principle. -/
theorem resistance_and_transience (p : CriticalOffspring) :
    (∫⁻ ω, traceResistance ω ∂spatialLaw p 5) < ⊤ ∧
      ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨C,_,hs⟩ := shell_energy_log_sq p
  exact resistance_and_transience_of_shell p C (fun {k} hk ↦ hs k hk)

end BRW.Simplified

namespace BRW

/-- Theorem 1.1 of the simplified manuscript, using its missing-bond
exploration and displaced five-dimensional flow, and shared high-dimensional recurrence. -/
theorem main_simplified : MainTheoremStatement :=
  ⟨fun p ↦ (Simplified.resistance_and_transience p).2,fun p d _ hd ↦ recurrence_unconditional p d hd⟩

end BRW
