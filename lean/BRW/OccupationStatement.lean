module

public import BRW.Model
public import BRW.OccupationKernel

@[expose] public section

/-! The four conclusions of Lemma 2.1 for the spatial Kesten product law. -/

noncomputable section

namespace BRW

open LatticeProb MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The lattice cube of real radius `r` in the maximum norm. -/
def latticeCube (z : Site d) (r : ℝ) : Finset (Site d) :=
  Finset.Icc (fun i ↦ z i - ⌊r⌋) (fun i ↦ z i + ⌊r⌋)

variable [NeZero d]

/-- The expectation permits an infinite number of particles at a site. -/
def meanLocalTime (p : CriticalOffspring) (y v : Site d) : ℝ≥0∞ :=
  ∫⁻ ω, particleLocalTime y ω v ∂spatialLaw p d

/-- Lemma 2.1. On the lattice `dist` is the maximum of the coordinate distances.
The constant can depend on the dimension and the offspring law. -/
def MeanOccupationStatement (p : CriticalOffspring) (d : ℕ) [NeZero d] : Prop :=
  4 < d →
    (∀ y v : Site d, meanLocalTime p y v = BRW.srwGreen y v + p.variance * srwGPG y v) ∧
    (∃ C : ℝ, 0 < C ∧
      (∀ y v : Site d, meanLocalTime p y v ≤
        ENNReal.ofReal (C * (1 + dist y v) ^ ((4 : ℝ) - (d : ℝ)))) ∧
      (∀ (y z : Site d) (r : ℝ), 1 ≤ r →
        (∫⁻ ω, ∑ v ∈ latticeCube z r, particleLocalTime y ω v ∂spatialLaw p d) ≤
          ENNReal.ofReal (C * r ^ 4))) ∧
    (∀ y : Site d, ∀ᵐ ω ∂spatialLaw p d, ∀ v : Site d, particleLocalTime y ω v < ∞)

/-- Simultaneous finiteness follows from finite first moments and countability. -/
theorem localTimes_finite_ae (p : CriticalOffspring) (y : Site d)
    (h : ∀ v, meanLocalTime p y v < ∞) :
    ∀ᵐ ω ∂spatialLaw p d, ∀ v : Site d, particleLocalTime y ω v < ∞ :=
  ae_all_iff.mpr fun v ↦ ae_lt_top (measurable_particleLocalTime y v) (h v).ne

end BRW
