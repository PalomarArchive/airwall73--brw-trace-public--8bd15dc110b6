module

public import BRW.CompletedMatching

@[expose] public section

/-! Local change of matching law used in the proof of the cutting identity. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BRW.Shearer

/-- Turning one candidate into an additional true pair multiplies the old law
by its conductance on the event that it occurs, and gives zero mass outside
that event. This is the local change of law at the cut bond. -/
theorem conditionedLaw_adjoin {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (t : Finset (α × β)) (e : α × β)
    (ht : IsMatching t) (hte : IsMatching (insert e t)) (he : e ∉ t)
    (hN : 2 ≤ terminalCount α β) :
    conditionedLaw (insert e t) =
      (4 * (terminalCount α β : ℝ≥0∞)) • (conditionedLaw t).restrict {s | e ∈ s} := by
  have hset : ({s : Finset (α × β) | e ∈ s} ∩ {s | t ⊆ s}) = {s | insert e t ⊆ s} := by
    ext s
    exact Finset.insert_subset_iff.symm
  simp only [conditionedLaw, ite_eq_left hN, ProbabilityTheory.cond, bondLaw_contains t ht hN,
    bondLaw_contains (insert e t) hte hN, ENNReal.inv_pow, inv_inv,
    Finset.card_insert_of_notMem he, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_mem_finset e), hset, smul_smul]
  rw [pow_succ']

end BRW.Shearer
