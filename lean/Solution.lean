module

public import BRW.RegistryNetwork
public import BRW.MergedMain
public import BRW.MergedTraceWitness

@[expose] public section

/-!
# Theorems 1.1 and 1.2

Use the construction on the marked tree for the threshold and the mean resistance.
For the flow itself use its conditional projection onto the observed bonds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BRW.Palomar

theorem onEdges_eq (ω : Draw 5) (K : Current) :
    onEdges ω K = Merged.restrictFlow ω K :=
  funext fun e ↦ (Merged.restrict_value ω K e).symm

end BRW.Palomar

namespace BRW
open Palomar

/-- Theorem 1.1. Almost surely the walk is transient in d = 5 and recurrent in d ≥ 6. -/
theorem main_merged :
    (∀ p : CriticalOffspring, ∀ᵐ ω ∂sampleLaw p 5, returnProb ω < 1) ∧
    (∀ (p : CriticalOffspring) (d : ℕ) (h : 6 ≤ d),
      letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 6) h)⟩
      ∀ᵐ ω ∂sampleLaw p d, returnProb ω = 1) := by
  exact ⟨fun p ↦ Construction.main_merged.1 p,
    fun p d h ↦ Construction.main_merged.2 p d h⟩

/-- Theorem 1.2. In five dimensions a measurable function of the trace gives a unit
flow of finite mean energy, and the effective resistance has finite mean. -/
theorem flow_merged (p : CriticalOffspring) :
    Measurable bonds ∧
    (∃ θ : Bonds → Current, Measurable θ ∧
      (∀ᵐ ω ∂sampleLaw p 5, UnitFlow ω (onEdges ω (θ (bonds ω)))) ∧
      AEMeasurable (fun ω ↦ energy ω (onEdges ω (θ (bonds ω)))) (sampleLaw p 5) ∧
      (∫⁻ ω, energy ω (onEdges ω (θ (bonds ω))) ∂sampleLaw p 5) < ⊤) ∧
    Measurable resistance ∧ (∫⁻ ω, resistance ω ∂sampleLaw p 5) < ⊤ := by
  obtain ⟨θ, hm, hu, _, hfin⟩ := Merged.OnTrace.trace_only p
  have hr : resistance = @Merged.traceInfResistance 5 := funext resistance_eq
  refine ⟨Merged.OnTrace.measurable_bonds, ⟨θ, hm, ?_, ?_, ?_⟩,
    hr.symm ▸ Merged.measurable_traceInfResistance, ?_⟩
  · filter_upwards [hu] with ω hω
    rw [unitFlow_iff, onEdges_eq]
    exact hω.2
  · have h := Merged.OnTrace.energy_measurable.comp (hm.comp Merged.OnTrace.measurable_bonds)
    refine h.aemeasurable.congr ?_
    filter_upwards [hu] with ω hω
    rw [energy_eq, onEdges_eq]
    exact (Merged.restrict_energy _ _ hω.1).symm
  · refine lt_of_eq_of_lt (lintegral_congr ?_) hfin
    intro ω
    exact (energy_eq ω _).trans (congrArg (Merged.traceNet ω).energy (onEdges_eq ω _))
  · rw [hr]
    exact (Construction.flow_merged p).2

end BRW

#print axioms BRW.main_merged
#print axioms BRW.flow_merged
