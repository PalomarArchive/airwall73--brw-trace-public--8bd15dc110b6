module

public import BRW.MergedStarEvents

@[expose] public section

/-! Dec23 (4.6) in terms of the actual regular conditional probability
of an event of the entire trajectory. One null set suffices for every
finite root side and every possible joining label. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace BRW.Merged.Star
open Cut Five

variable [ambientStar : StarDimension]

theorem occurrence_probability (p : CriticalOffspring) :
    ∀ᵐ D ∂observationLaw p, ∀ A : Finset Name, (A : Set Name) ⊆ Prod.fst '' D.stars →
      ∀ f : NamedEdge starDim, posterior p D (event A {f}) =
        if f ∈ crossing D A then
          posterior p D (event A Set.univ) * ((D.conductance f : ℝ≥0∞) / cutConductance D A)
        else 0 := by
  filter_upwards [regular p] with D r A ha f
  split
  · rename_i hf
    rw [r.event_mass A {f} (measurable_single A f),r.event_mass A Set.univ (measurable_occ A)]
    have ho : intensity p D (eventMark A Set.univ) = alpha (intensity p) D A := by
      simp [eventMark,alpha]
    rw [ho]
    exact (r.exchange _ A.finite_toSet ha).2 f hf
  · exact r.no_edge A f (by assumption)

end BRW.Merged.Star
