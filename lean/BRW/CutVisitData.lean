module

public import BRW.CuttingStatement
public import BRW.OrdinarySpatial

@[expose] public section

/-! Visits to a cube and the two statements of §§3.2–3.4 of the revised paper.
The ordinary sample fixes the radius. All visits are counted on the other tree. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

/-- All actual particles of the whole spatial tree in the cube, including
leaves. Two vertices at the same site give distinct visits. -/
def visitSet (r : ℝ) (T : SpatialTree starDim) : Set T.vertices :=
  {v | T.site v.val ∈ latticeCube 0 r}

/-- Extended count, defined even on samples with infinitely many visits. -/
def visitCount (r : ℝ) (T : SpatialTree starDim) : ℝ≥0∞ :=
  ((visitSet r T).encard : ℝ≥0∞)

/-- A tree with no visits contributes zero (the paper's 0/0 convention).
An infinite count also has reciprocal zero in `ℝ≥0∞`. -/
def invVisits (r : ℝ) (T : SpatialTree starDim) : ℝ≥0∞ :=
  if visitCount r T = 0 then 0 else (visitCount r T)⁻¹

/-- Reroot at each visit, keeping absolute positions and forgetting the labels. -/
def visitSum (r : ℝ) (T : SpatialTree starDim) (F : RootedTreeClass starDim → ℝ≥0∞) :=
  ∑' v : visitSet r T, F (rootAt T v.val)

def atStarts (p : CriticalOffspring) (r : ℝ)
    (f : Site starDim → SpatialSample starDim → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x ∈ latticeCube 0 r, ∫⁻ ω, f x ω ∂spatialLaw p starDim

/-- Sum over starting sites of the expected reciprocal visit count. -/
def inverseMass (p : CriticalOffspring) (r : ℕ) : ℝ≥0∞ :=
  atStarts p r (fun x ω ↦ invVisits r (eternalTree x ω))

/-- Lemma 3.6, with a single constant for all integer radii, including zero. -/
def ReciprocalVisitsBound (p : CriticalOffspring) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ,
    inverseMass p r ≤ ENNReal.ofReal B * (1 + (r : ℝ≥0∞))

def cutFactor (p : CriticalOffspring) : ℝ≥0∞ := (2 * (starDim : ℝ≥0∞)) / (p.μ 0)^2

/-- The numerator already sums all crossing candidates and integrates the
names and completions. The reciprocal stays inside the eternal expectation.
See `visitForestValue_eq_atStarts_visitSum` for the expansion by marked visits. -/
def visitForestValue (p : CriticalOffspring) (Φ : TestInput → ℝ≥0∞)
    (t : OrdinarySample) : ℝ≥0∞ :=
  let r : ℝ := (Ord.radiusNat t : ℕ)
  atStarts p r (fun x ω ↦
    invVisits r (eternalTree x ω) * forestValue Φ t (eternalTree x ω))

/-- Proposition 3.8, using the local visit average at the ordinary radius. -/
def VisitCutIdentity (p : CriticalOffspring) : Prop :=
  ∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
    (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
      cutFactor p * ∫⁻ t, visitForestValue p Φ t ∂ordinarySpatialLaw p

end BRW.Cut
