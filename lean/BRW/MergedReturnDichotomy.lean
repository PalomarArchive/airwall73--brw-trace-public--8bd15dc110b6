module

public import BRW.MergedTraceWalk
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import all BRW.MergedMarkov

@[expose] public section

/-! Dec23 §1.1. For a fixed kernel, a positive probability of never
returning implies finitely many visits almost surely. Together with
return_one_iff this gives both almost-sure assertions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace BRW.Merged

namespace Markov
open BRW.Merged.Markov (visit)
open private window_meas from BRW.MergedMarkov
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (P : Kernel V V) [IsMarkovKernel P] (o : V)

theorem finite_mean_visits (h : law P o (returns o) < 1) :
    (∑' n, law P o (visit o n)) ≠ ⊤ := by
  have hm (n : ℕ) : MeasurableSet (lastVisit o n) :=
    .iInter fun k ↦ window_meas o n k
  have hd (m n : ℕ) (h : m < n) : Disjoint (lastVisit o m) (lastVisit o n) := by
    apply Set.disjoint_left.mpr
    intro w h₁ h₂
    exact (mem_lastVisit o |>.mp h₁).2 (n-m-1)
      (by rw [show m+(n-m-1)+1 = n by omega]; exact ((mem_lastVisit o).mp h₂).1)
  have hpair : Pairwise (fun i j ↦ Disjoint (lastVisit o i) (lastVisit o j)) :=
    fun _ _ h ↦ h.lt_or_gt.elim (hd _ _) fun e ↦ (hd _ _ e).symm
  have hs : law P o (⋃ n, lastVisit o n) =
      (∑' n, law P o (visit o n)) * law P o (returns o)ᶜ := by
    rw [measure_iUnion hpair hm, ← ENNReal.tsum_mul_right]
    exact tsum_congr (lastVisit_mass P o)
  have hp : law P o (returns o)ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurable_returns o)]
    exact (tsub_pos_of_lt h).ne'
  intro he
  rw [he,ENNReal.top_mul hp] at hs
  exact measure_ne_top _ _ hs

theorem transient_visits (h : law P o (returns o) < 1) :
    law P o (returnsInfinitelyOften o) = 0 := by
  have hz := ae_eventually_notMem (finite_mean_visits P o h)
  refine measure_mono_null ?_ (ae_iff.mp hz)
  intro w hw hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  obtain ⟨m,hm,he⟩ := hw N
  exact hN m hm he

end Markov

theorem trace_dichotomy {d : ℕ} (ω : SpatialSample d) :
    traceReturnProb 0 ω = if firstReturn ω = 1 then 1 else 0 := by
  split
  · exact (firstReturn_one_iff ω).mp ‹_›
  · rename_i h
    exact Markov.transient_visits (neighborKernel (traceNeighbors 0 ω))
      (traceRoot 0 ω) (lt_of_le_of_ne prob_le_one h)

end BRW.Merged
