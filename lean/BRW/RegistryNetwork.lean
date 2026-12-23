module

public import BRW.RegistryModel
public import BRW.MergedTraceWalk

@[expose] public section

/-!
The public model uses the same product law and quenched walk as the construction.
The network implementation uses a finite incidence set for divergence. Here we
identify that finite sum with the sum over all edges in the statement.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace BRW.Palomar

theorem sampleLaw_eq (p : CriticalOffspring) (d : ℕ) [NeZero d] :
    sampleLaw p d = spatialLaw p d := rfl

theorem returnProb_eq {d : ℕ} (ω : Draw d) :
    returnProb ω = Merged.firstReturn ω := rfl

variable (ω : Draw 5)

theorem unitFlow_at_edges {V E : Type} [DecidableEq V] (G : Merged.Network V E)
    (o : V) (J : E → ℝ) :
    (∀ x : V, (∑' e : E, J e *
      ((if (G.ends e).1 = x then 1 else 0) - (if (G.ends e).2 = x then 1 else 0))) =
      if x = o then 1 else 0) ↔ G.UnitFlow o J := by
  apply forall_congr'
  intro x
  rw [tsum_eq_sum (s := G.inc x)]
  · have h (e : E) : ((if (G.ends e).1 = x then (1 : ℝ) else 0) -
        (if (G.ends e).2 = x then 1 else 0)) = Simplified.Segment.cutSign G.ends {x} e := by
      by_cases ha : (G.ends e).1 = x <;> by_cases hb : (G.ends e).2 = x <;>
        simp [Simplified.Segment.cutSign, ha, hb]
    simp only [h, Merged.Network.div, Simplified.Segment.vertexDivergence]
    by_cases hx : x = o <;> simp [hx]
  · intro e he
    rw [G.mem_inc] at he
    simp [(not_or.mp he).1, (not_or.mp he).2]

theorem unitFlow_iff (J : Edge ω → ℝ) :
    UnitFlow ω J ↔ (Merged.traceNet ω).UnitFlow (traceRoot 0 ω) J :=
  unitFlow_at_edges (V := ↥(visited ω)) (E := Edge ω) (Merged.traceNet ω) (origin ω) J

theorem energy_eq (J : Edge ω → ℝ) :
    energy ω J = (Merged.traceNet ω).energy J := by
  apply tsum_congr
  intro e
  change ENNReal.ofReal (J e ^ 2) = ENNReal.ofReal (J e ^ 2 / 1)
  rw [div_one]

theorem resistance_eq : resistance ω = Merged.traceInfResistance ω := by
  unfold resistance Merged.traceInfResistance Merged.Network.resistance
  apply iInf_congr
  intro J
  simp only [unitFlow_iff, energy_eq]

end BRW.Palomar
