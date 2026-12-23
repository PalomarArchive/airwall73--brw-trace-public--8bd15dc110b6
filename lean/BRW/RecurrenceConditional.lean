module

public import BRW.RecurrenceCanonicalNetwork
public import BRW.RecurrenceRealizedNetwork
public import BRW.RecurrenceThomson
public import BRW.RecurrencePublicExchange
public import BRW.RecurrenceDerivedWeights

@[expose] public section

/-! Theorem 1.6, high-dimensional branch. The only probabilistic hypotheses
are the exchange identity and the contact-tightness bound. The positive colony
weights, marked network, auxiliary randomness and measurable ray cuts are constructed. -/

noncomputable section
open MeasureTheory LatticeProb
open scoped ENNReal

namespace BRW.Recurrence

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)

/-- Positive coefficients obtained from the concrete plane-configuration sum
and the single-deletion estimate, for the fixed positive-support offspring count. -/
def section5Weights (p : CriticalOffspring) (d : ℕ) [NeZero d] : BudWeights p d :=
  Colonies.derivedWeightExpansion p (Colonies.exists_bud_offspring_count p).choose
    (Colonies.exists_bud_offspring_count p).choose_spec.1 (Colonies.exists_bud_offspring_count p).choose_spec.2

theorem gamma_realized_ae (hd : 6 ≤ d) :
    ∀ᵐ z ∂markedLaw p d, ∃ R : Colonies.FreeTreeRealization (gamma W) z z.1 (marking p z),
      R.fixed = fixedAt W z := by
  have hπ : MeasurePreserving Prod.fst (markedLaw p d) (spatialLaw p d) := measurePreserving_fst
  filter_upwards [markedGraph_coding_ae W hd, hπ.quasiMeasurePreserving.ae
    (Colonies.finite_colonies_ae (0 : Site d) p (show 4 < d by omega)), hπ.quasiMeasurePreserving.ae
    (spatial_spine_root_sides_finite_ae p d)] with z h hcol hroot
  obtain ⟨R, hfixed, hkeep⟩ := h
  obtain ⟨R', hr⟩ := (markedGraph W).realizes z R hkeep (hcol (marking p z)) hroot
  exact ⟨R',hr.trans hfixed⟩

/-- Lemma 5.7 on the actual marked space, in the paper's infinite-flow convention. -/
theorem gamma_resistance_formula
    (hExchange : PublicUniformExchange W (gamma W)) :
    (gamma W).thomsonResistance =ᵐ[markedLaw p d]
      condLExp (observedSpace W) (markedLaw p d) (gamma W).reciprocalSum :=
  (gamma W).thomson_resistance_formula_of_observable (mΩ := markedSpace d) (markedLaw p d)
    (observedSpace_le W (measurable_observe W)) (gamma_observable W)
    ((publicUniformExchange_iff W (gamma W)).mp hExchange)

/-- Almost-sure divergence of the actual reciprocal cut sum from Lemma 5.9. -/
theorem gamma_reciprocalSum_top_ae (hd : 6 ≤ d)
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ z ∂markedLaw p d, (gamma W).reciprocalSum z = ∞ :=
  freeRay_reciprocalSum_top_ae p d hd W (gamma W) (gamma_realized_ae W hd) hContacts

end BRW.Recurrence

namespace BRW
open Recurrence

/-- The same implication for any choice of positive expansion coefficients. -/
theorem recurrence_conditional_with_weights (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (W : BudWeights p d)
    (hExchange : PublicUniformExchange W (gamma W))
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 :=
  recurrence_conditional_of_realization p d hd W (gamma W) (gamma_observable W) (gamma_realized_ae W hd)
    ((publicUniformExchange_iff W (gamma W)).mp hExchange) hContacts

/-- The d ≥ 6 branch of Theorem 1.6 for the original spatial Kesten law and
the original trace walk, conditional on Proposition 5.6 and Lemma 5.9. -/
theorem recurrence_conditional (p : CriticalOffspring) (d : ℕ) [NeZero d] (hd : 6 ≤ d)
    (hExchange : PublicUniformExchange (section5Weights p d) (gamma (section5Weights p d)))
    (hContacts : ContactsGrowLinearly (spatialLaw p d) contactCount) :
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1 :=
  recurrence_conditional_with_weights p d hd (section5Weights p d) hExchange hContacts

end BRW
