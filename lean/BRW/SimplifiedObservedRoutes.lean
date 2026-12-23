module

public import BRW.MergedStarDraw
public import BRW.SimplifiedRouteColumn

@[expose] public section

/-! Recovering actual matchings and their conductance-weighted column on
the sampling space used for the conditional displaced flow. -/

noncomputable section
open LatticeProb MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical ProbabilityTheory

namespace BRW.Simplified

variable [shiftPower : ShiftExponent]
open Cut Five
/-- Almost every encoded observation in the shift experiment comes from an
actual draw on that very tree with injective names and a matching on every bond. -/
theorem shiftObservation_good_draw (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    ∃ u : Draw t.1.1, Function.Injective u.1 ∧ (∀ b, Shearer.IsMatching (u.2 b)) ∧
      shiftObservation t = observed t.1.1 u := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Merged.Star.realized (ambientStar := fiveStarDimension) p)] with t h
  obtain ⟨_,u,hi,hm,he,_⟩ := h
  exact ⟨u,hi,fun b ↦ (hm b).1,he⟩

/-- The column estimate uses the same observation, physical particle counts,
and probability law as the actual conditional spine flow. -/
theorem shiftExperiment_column (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p, ∀ z i
    (F : Finset (Candidate (shiftObservation t))), let D := shiftObservation t
      let s := shiftScale D z
      (∑ e ∈ F, conductance D e * (routeUse D (project e) z i).toReal) ≤
        320 * (5^5 * (32/s)^5) * ∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 t.1.1 w).toReal)^2 := by
  filter_upwards [shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
    ((meanOccupation p 5 (by decide)).2.2 (0 : Site 5)),(shiftExperiment_tree p).quasiMeasurePreserving.ae
    (finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5))] with t ht hω hf
  obtain ⟨u,hi,hm,he⟩ := ht
  rw [he]
  exact routeUse_column_of_draw _ hf hω u hi hm

end BRW.Simplified
