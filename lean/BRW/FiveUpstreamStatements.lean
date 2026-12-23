module

public import BRW.OccupationStatement
public import BRW.BondSides
public import BRW.KilledTraceVoltage

@[expose] public section

/-! Two upstream analytic inputs for the proof of the shell estimate.
The conditional main theorem can take Lemma 4.9 itself as an input.
These definitions specify two earlier results used to prove it. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical
namespace BRW.Five

def presentBond (y : Site 5) (ω : SpatialSample 5) (x v : Site 5) : Prop :=
  (ambientTrace (kestenTree ω.1) (position y ω.2)).Adj x v

def largeOccupationAtMissingBond (C : ℝ) (y z x v : Site 5) (R s : ℝ) :
    Set (SpatialSample 5) :=
  {ω | ¬ presentBond y ω x v ∧
    ENNReal.ofReal ((C * R ^ 3 * Real.sqrt (Real.log (2 * R)) * s) ^ 2) <
      ∑ u ∈ latticeCube z R, (particleLocalTime y ω u) ^ 2}

/-- Lemma 4.2. Testing the conditional bound on every measurable event of
the spatial spine includes the unconditional bound by taking the full event.
The squared threshold preserves the intended inequality at infinite local time. -/
def EmptyBondOccupation (p : CriticalOffspring) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (y z x v : Site 5) (R s : ℝ),
    1 ≤ R → 1 ≤ s → (lattice 5).Adj x v → x ∈ latticeCube z R → v ∈ latticeCube z R →
    ∀ A : Set (ℕ → Site 5), MeasurableSet A →
      let event := (fun ω : SpatialSample 5 ↦ spatialSpine y ω) ⁻¹' A
      spatialLaw p 5 (event ∩ largeOccupationAtMissingBond C y z x v R s) ≤
        ENNReal.ofReal (C * Real.exp (-s)) * spatialLaw p 5 event

theorem emptyBondOccupation_unconditional {p : CriticalOffspring} (h : EmptyBondOccupation p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y z x v : Site 5) (R s : ℝ),
      1 ≤ R → 1 ≤ s → (lattice 5).Adj x v → x ∈ latticeCube z R → v ∈ latticeCube z R →
        spatialLaw p 5 (largeOccupationAtMissingBond C y z x v R s) ≤
          ENNReal.ofReal (C * Real.exp (-s)) := by
  obtain ⟨C, hC, ht⟩ := h
  refine ⟨C, hC, ?_⟩
  intro y z x v R s hR hs hx hu hv
  simpa using ht y z x v R s hR hs hx hu hv Set.univ MeasurableSet.univ

/-- A side-s lattice cube with lower corner a, enlarged about the same
center by adding `margin` sites on each face. -/
def sideCube (a : Site 5) (s margin : ℕ) : Finset (Site 5) :=
  Finset.Icc (fun i ↦ a i - (margin : ℤ)) (fun i ↦ a i + (s : ℤ) - 1 + margin)

def full (ω : SpatialSample 5) (Q : Finset (Site 5)) : Prop :=
  ∀ x ∈ Q, ∀ v ∈ Q, (lattice 5).Adj x v → presentBond 0 ω x v

/-- Each positive coordinate direction counts its lattice bond once. -/
def latticeBoxEnergy (Q : Finset (Site 5)) (h : Site 5 → ℝ) : ℝ :=
  ∑ x ∈ Q, ∑ i : Fin 5, if x + unit i ∈ Q then (h x - h (x + unit i)) ^ 2 else 0

/-- Lemma 4.5, restricted to the killing sequence used in Theorem 4.11. -/
def FullCubeGradient (ω : SpatialSample 5) (h : ℕ → Site 5 → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Site 5) (s : ℕ), 1 ≤ s →
    let Q := sideCube a s (2*s)
    (0 : Site 5) ∉ Q → full ω Q →
    ∀ x ∈ sideCube a s 0, ∀ i : Fin 5,
      (h n x - h n (x + unit i)) ^ 2 ≤ C / (s : ℝ) ^ 5 * latticeBoxEnergy Q (h n)

/-- The uniform full-cube gradient assertion for the actual trace voltages.
This is a statement of the analytic input to Lemma 4.9. -/
def FullCubeGradientEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ω : SpatialSample 5, FullCubeGradient ω (traceKilledVoltage 0 ω) C

end BRW.Five
