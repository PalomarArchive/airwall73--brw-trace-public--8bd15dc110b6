module

public import BRW.MergedLowField
public import BRW.MergedCapacityCount
public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! A successful trial supplies a real vertex in this bush. The root
of the bush is tested as well as the first available side tree. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Merged.Low
open BRW.Ord Capacity

variable {d : ℕ}

def available := {m : MarkedFamily | 2 ≤ m.1}

def reaches (z : Site d) := {t : Sample d |
  z = 0 ∨ t ∈ visitsSet {0} (z + dirVec (t.2 []))}

def trial (z : Site d) := available ×ˢ reaches z

theorem measurable_reaches (z : Site d) : MeasurableSet (reaches z) := by
  by_cases hz : z = 0
  · simp [reaches,hz]
  have h := measurableSet_eq_fun (measurable_enters {0} z) (measurable_const (a := (1:ℝ≥0∞)))
  simpa [reaches,hz,enters,success] using h

theorem measurable_trial (z : Site d) : MeasurableSet (trial z) :=
  (Set.to_countable available).measurableSet.prod (measurable_reaches z)

variable [NeZero d] (p : CriticalOffspring)

theorem available_pos : 0 < p.markedLaw.toMeasure available := by
  obtain ⟨k,hk,h⟩ := Colonies.exists_bud_offspring_count p
  have hp : 0 < (k:ℝ≥0∞) := by exact_mod_cast (show 0 < k by omega)
  have ht := pos_of_ne_zero (mul_ne_zero hp.ne' h.ne')
  rw [← p.marked_size_mass k] at ht
  exact ht.trans_le (measure_mono fun m hm ↦ show 2 ≤ m.1 from (show m.1 = k from hm).symm ▸ hk)

theorem reaches_le (z : Site d) :
    law p d {t | 0 < visits z 0 t} ≤ law p d (reaches z) := by
  by_cases hz : z = 0
  · exact measure_mono fun _ _ ↦ Or.inl hz
  have hs : law p d {t | 0 < visits z 0 t} = hitE {0} p z := by
    simp [hitE,union_visits]
  rw [hs]
  refine (deficit {0} p (x := z) (by simpa using hz)).1.trans ?_
  rw [← enters_mean,← lintegral_indicator_one (measurable_reaches z)]
  exact le_of_eq (lintegral_congr fun t ↦ by
    simp [enters,success,Set.indicator_apply,reaches,hz])

theorem trial_le (z : Site d) :
    p.markedLaw.toMeasure available * law p d {t | 0 < visits z 0 t} ≤ trialLaw p d (trial z) := by
  rw [trialLaw,trial,Measure.prod_prod]
  exact mul_le_mul_right (reaches_le p z) _

end BRW.Merged.Low
