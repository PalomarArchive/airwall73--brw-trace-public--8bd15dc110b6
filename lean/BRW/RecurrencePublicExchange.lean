module

public import BRW.RecurrenceObservation
public import BRW.RecurrenceExchange
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-! Proposition 5.6 expressed with test functions on the actual public
record, a finite side and one labelled edge. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BRW.Recurrence

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} (W : BudWeights p d)
  (D : RecurrenceRayData (MarkedSample d))

/-- The exchange test has precisely the three arguments in Proposition 5.6.
The sum ranges over the ray on both sides. -/
def PublicUniformExchange : Prop :=
  ∀ Φ : PublicData d × Finset ℕ × ℕ → ℝ≥0∞, Measurable Φ →
    (∫⁻ z, ∑' n, Φ (observe z W, D.side z n, D.rayEdge z n) ∂markedLaw p d) =
      ∫⁻ z, ∑' n, (D.cutSize z n : ℝ≥0∞)⁻¹ *
        ∑ e ∈ D.boundary z (D.side z n), Φ (observe z W, D.side z n, e) ∂markedLaw p d

/-- Every observation-measurable section factors through the actual public
record by Doob–Dynkin. The two discrete arguments are countable, hence the
sections assemble to a jointly measurable test function. -/
theorem publicUniformExchange_iff :
    PublicUniformExchange W D ↔
      D.UniformExchange (mΩ := markedSpace d) (markedLaw p d) (observedSpace W) := by
  constructor
  · intro h Φ hΦ
    have factors (A : Finset ℕ) (e : ℕ) :
        ∃ f : PublicData d → ℝ≥0∞, Measurable f ∧ Φ A e = f ∘ (fun z => observe z W) :=
      (hΦ A e).exists_eq_measurable_comp
    choose f hf he using factors
    let F (x : PublicData d × Finset ℕ × ℕ) := f x.2.1 x.2.2 x.1
    have hF : Measurable F := measurable_from_prod_countable_left (fun a => hf a.1 a.2)
    have eq : Φ = fun A e z => F (observe z W, A, e) :=
      funext fun A => funext fun e => he A e
    rw [eq]
    exact h F hF
  · intro h F hF
    let obs (z : MarkedSample d) := observe z W
    have hobs : Measurable[observedSpace W] obs := comap_measurable _
    apply h (fun A e z => F (obs z, A, e))
    intro A e
    exact hF.comp (hobs.prodMk measurable_const)

end BRW.Recurrence
