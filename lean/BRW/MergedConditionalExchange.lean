module

public import BRW.MergedObservation
public import BRW.MergedNamedEdges
public import BRW.SimplifiedDimerRayExchange

@[expose] public section

/-! Disintegrating Proposition 7.3 before removing a size cutoff. A
single probability-one event handles every cutoff and countably many
tests of the entire named physical bond. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified.Dimer
attribute [local instance] publicCutSigma

variable {d : ℕ} [NeZero d] (p : CriticalOffspring) (hd : 2 ≤ d)

theorem boundedRayMass_localize (S : Set (MarkedObservation d)) (t : ℕ) (b : Bool)
    (h : PublicCutData d → ℝ≥0∞) :
    boundedRayMass b hd t ((Prod.fst ⁻¹' S).indicator h) =
      (sampledObservation hd ⁻¹' S).indicator (boundedRayMass b hd t h) := by
  funext Z
  by_cases he : sampledObservation hd Z ∈ S
  · simp [Set.indicator_apply,boundedRayMass,rayScoreAt,he]
  · simp [Set.indicator_apply,boundedRayMass,rayScoreAt,he]

theorem conditional_uniform (h5 : 5 ≤ d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞)
    (hm : Measurable h) :
    ∀ᵐ Z ∂markedInputLaw p hd,
      (∫⁻ W, boundedRayMass false hd t h W ∂posterior p hd Z) =
        ∫⁻ W, boundedRayMass true hd t h W ∂posterior p hd Z := by
  apply posterior_exchange (obs_measurable hd)
    (aemeasurable_boundedRayMass p h5 t false h hm)
    (aemeasurable_boundedRayMass p h5 t true h hm)
  intro S hS
  let h' := (Prod.fst ⁻¹' S).indicator h
  have hm' : Measurable h' :=
    hm.indicator (show MeasurableSet (Prod.fst ⁻¹' S : Set (PublicCutData d)) from hS)
  obtain ⟨a,b⟩ := public_ray_integrals p h5 t h' hm'
  rw [bounded_public_exchange p h5 t] at a
  have e := a.symm.trans b
  simp only [h',boundedRayMass_localize, lintegral_indicator (obs_measurable hd hS)] at e
  exact e

def bondScore (U : Set (Directed d)) (P : PublicCutData d) : ℝ≥0∞ :=
  if P.2.2 ∈ U then 1 else 0

omit [NeZero d] in
theorem measurable_bondScore {U : Set (Directed d)} (hU : MeasurableSet U) :
    Measurable (bondScore U) :=
  Measurable.ite (PublicProbe.bond _ hU).measurable_holds measurable_const measurable_const

def BondExchange (Z : MarkedInput d) :=
  ∀ (t : ℕ) (L : OpenCode (Directed d)),
    let h := bondScore (hitRegion L)
    let ν := posterior p hd Z
    AEMeasurable (boundedRayMass false hd t h) ν ∧
    AEMeasurable (boundedRayMass true hd t h) ν ∧
    (∫⁻ W, boundedRayMass false hd t h W ∂ν) = ∫⁻ W, boundedRayMass true hd t h W ∂ν

theorem bond_exchange_ae (h5 : 5 ≤ d) :
    ∀ᵐ Z ∂markedInputLaw p hd, BondExchange p hd Z := by
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro L
  have mh := measurable_bondScore (open_hitRegion L).measurableSet
  have ma := posterior_measurable (obs_measurable hd) (aemeasurable_boundedRayMass p h5 t false _ mh)
  have mb := posterior_measurable (obs_measurable hd) (aemeasurable_boundedRayMass p h5 t true _ mh)
  exact ma.and (mb.and (conditional_uniform p hd h5 t _ mh))

end BRW.Merged
