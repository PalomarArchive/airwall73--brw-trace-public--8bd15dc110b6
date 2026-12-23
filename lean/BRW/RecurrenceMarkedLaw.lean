module

public import BRW.RecurrenceColonyWeights
public import BRW.UniformNames

@[expose] public section

/-! Product randomness for the spatial Kesten tree and its fair bud coins.
Two uniform fields choose the empty/nonempty mark and its conditional value.
A separate field supplies the colony names. -/

noncomputable section
open MeasureTheory
namespace BRW.Recurrence

abbrev MarkFields := (List ℕ → Bool) × ((List ℕ → Name) × ((List ℕ → Name) × (List ℕ → Name)))
abbrev MarkedSample (d : ℕ) := SpatialSample d × MarkFields

/-- The full product σ-algebra, fixed before specifying the observed one. -/
abbrev markedSpace (d : ℕ) : MeasurableSpace (MarkedSample d) := inferInstance

def markLaw : Measure MarkFields :=
  Colonies.budCoinLaw.prod ((nameLaw (List ℕ)).prod ((nameLaw (List ℕ)).prod (nameLaw (List ℕ))))

instance : IsProbabilityMeasure markLaw := by
  let _ : IsProbabilityMeasure Colonies.budCoinLaw :=
    inferInstanceAs (IsProbabilityMeasure (BranchingProcess.fieldMeasure Colonies.fairCoin.toMeasure))
  unfold markLaw
  infer_instance

def markedLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (MarkedSample d) :=
  (spatialLaw p d).prod markLaw

instance (p : CriticalOffspring) (d : ℕ) [NeZero d] : IsProbabilityMeasure (markedLaw p d) :=
  inferInstanceAs (IsProbabilityMeasure ((spatialLaw p d).prod markLaw))

def marking {d : ℕ} (p : CriticalOffspring) (z : MarkedSample d) : Colonies.BudMarking :=
  ⟨(Colonies.exists_bud_offspring_count p).choose, z.2.1⟩

theorem marking_admissible {d : ℕ} (p : CriticalOffspring) (z : MarkedSample d) :
    (marking p z).Admissible p := (Colonies.exists_bud_offspring_count p).choose_spec

end BRW.Recurrence
