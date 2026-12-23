module

public import BRW.Occupation
public import BRW.Generation
public import BRW.PositionLaw

@[expose] public section

/-! The occupation identity for the spatial Kesten tree, before any estimates
on returns of the lattice walk. -/

noncomputable section

namespace BRW

open LatticeProb
open scoped ENNReal

variable {d : ℕ} [NeZero d]

/-- The expected contribution of generation `n` weights the transition mass
by `1 + n σ²`. The formula also permits an infinite mean occupation. -/
theorem meanLocalTime_eq_time_sum (p : CriticalOffspring) (y v : Site d) :
    meanLocalTime p y v = ∑' n : ℕ, (1 + (n : ℝ≥0∞) * p.variance) * srwMass n y v :=
  meanLocalTime_eq_time_sum_of_marginals p y v (generationMean p) (position_mass_eq y v)

/-- The exact first-moment formula of Lemma 2.1. -/
theorem meanLocalTime_eq_green (p : CriticalOffspring) (y v : Site d) :
    meanLocalTime p y v = BRW.srwGreen y v + p.variance * srwGPG y v :=
  (meanLocalTime_eq_time_sum p y v).trans (occupation_kernel_identity p.variance y v)

end BRW
