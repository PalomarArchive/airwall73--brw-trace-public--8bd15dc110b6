module

public import BRW.RecurrenceDeletionBound
public import BRW.RecurrenceInsertionMass
public import BRW.RecurrenceInsertionValid
public import BRW.RecurrenceWeightFinite
public import BRW.RecurrenceWeightInduction

@[expose] public section

/-! The positive expansion coefficients obtained from the actual colony
weights and the critical offspring law, for the least-entrance convention. -/

noncomputable section
open LatticeProb
open scoped ENNReal NNReal

namespace BRW.Colonies

variable {d : ℕ} [NeZero d]

def exitInsertion (p : CriticalOffspring) (k : ℕ) (hk : 2 ≤ k) (hm : 0 < p.μ k) :
    ExitInsertion p k d where
  graft := Insertion.graft k
  injective := Insertion.graft_injective hk
  cost := (Insertion.insertionCost p d k).toNNReal
  positive := ENNReal.toNNReal_pos (Insertion.insertionCost_pos p d k hm).ne'
    (Insertion.insertionCost_ne_top p d k)
  valid := Insertion.graft_valid hk
  weight := fun ℓ hJ hj hc => by
    rw [ENNReal.coe_toNNReal (Insertion.insertionCost_ne_top p d k)]
    exact Insertion.weight_graft p d k ℓ hJ hj hc

/-- The uniform single-deletion inequality in Step 2 of Lemma 5.3. -/
theorem colonyWeight_deletion_bound (p : CriticalOffspring) (k : ℕ) (hk : 2 ≤ k) (hm : 0 < p.μ k) :
    ∃ C : ℝ≥0, ∀ (I : Finset ℕ) (dir : ℕ → Dir d),
      ∑ i ∈ I, (colonyWeight p k (I.erase i) dir).toNNReal ≤
        C * (colonyWeight p k I dir).toNNReal :=
  (exitInsertion p k hk hm).deletion_bound (colonyWeight_ne_top p k)

/-- The expansion identity and strict positivity in Lemma 5.3. -/
def derivedWeightExpansion (p : CriticalOffspring) (k : ℕ) (hk : 2 ≤ k) (hm : 0 < p.μ k) :
    WeightExpansion p k d :=
  let h := colonyWeight_deletion_bound (d := d) p k hk hm
  WeightExpansion.ofDeletion p k h.choose (colonyWeight_ne_top p k) h.choose_spec

end BRW.Colonies
