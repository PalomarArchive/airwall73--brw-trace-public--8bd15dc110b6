module

public import BRW.SimplifiedOffspringRecord
public import BRW.SimplifiedForestAverage

@[expose] public section

/-! The exact one-inspection transition on the original forest. Conditional
on its response, the actual child trees and the unprocessed roots supply
the next list. Iteration therefore only conditions on coordinates already read. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration
open BRW.Ord (childSample)

/-- Child sites determined by the actual response at x. -/
def childSites (x : Site 5) (a : Response) : List (Site 5) :=
  List.ofFn fun i ↦ x + dirVec (a.2 i)

/-- Recombine the processed parent with its unread descendant statistics on one cylinder. -/
def responseTally (Q : Finset (Site 5)) (b e x : Site 5) (a : Response) (Y : Descendants a.1) : Tally Q :=
  parentTally Q b e x a.2 + ∑ i, treeTally Q b e (x+dirVec (a.2 i)) (asTrees Y i)

/-- Recombination is a measurable function of the fields below the revealed entrances. -/
theorem measurable_responseTally (Q : Finset (Site 5)) (b e x : Site 5) (a : Response) :
    Measurable (responseTally Q b e x a) :=
  (measurable_of_countable (fun s : Fin a.1 → Tally Q ↦ parentTally Q b e x a.2 + ∑ i, s i)).comp
    (Measurable.of_eval fun i ↦ (measurable_treeTally _ _ _ _).comp ((measurable_pi_apply i).comp (measurable_asTrees _)))

/-- The reconstructed counts and avoidance on a response cylinder are those of the original tree. -/
theorem responseTally_actual (Q : Finset (Site 5)) (b e x : Site 5) (a : Response) (T : Fin 1 → Ord.Sample 5)
    (ha : T ∈ responseEvent a) (ht : (ordinaryTree (T 0).1 : Set (List ℕ)).Finite) :
    responseTally Q b e x a (pendingFields (childFrontier a.1) T) = treeTally Q b e x (T 0) := by
  change readResponse T = a at ha
  subst a
  let S (i : Fin ((T 0).1 [])) := childSample (T 0) i.val
  have he : pendingFields (childFrontier ((T 0).1 [])) T = freshFields S := rfl
  simp only [responseTally,readResponse,he,treeTally_asTrees]
  exact (treeTally_children Q b e x (T 0) ht).symm

/-- A finite list of actual ordinary trees has finite genealogies simultaneously almost surely. -/
theorem finite_forest_ae (p : CriticalOffspring) (n : ℕ) :
    ∀ᵐ T ∂forestLaw p n, ∀ i, (ordinaryTree (T i).1 : Set (List ℕ)).Finite := by
  have h : ∀ᵐ t ∂Ord.law p 5, (ordinaryTree t.1 : Set (List ℕ)).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (Recurrence.ordinaryTree_finite_ae p)
  exact ae_all_iff.mpr fun i ↦ (measurePreserving_eval_infinitePi (fun _ : Fin n ↦ Ord.law p 5) i).quasiMeasurePreserving.ae h

/-- Partition one ordinary tree by its inspected degree and child directions and restart every actual child. -/
theorem inspect_root (p : CriticalOffspring) {Q} (b e x : Site 5) (f : Tally Q → ℝ≥0∞) :
    (∫⁻ t, f (treeTally Q b e x t) ∂Ord.law p 5) =
      ∑' a : Response, forestLaw p 1 (responseEvent a) *
        forestAverage p Q b e (childSites x a) (fun s ↦ f (parentTally Q b e x a.2 + s)) := by
  let μ := forestLaw p 1
  let v (T : Fin 1 → Ord.Sample 5) := f (treeTally Q b e x (T 0))
  have hp := measurePreserving_eval_infinitePi (fun _ : Fin 1 ↦ Ord.law p 5) (0 : Fin 1)
  have hm := (measurable_of_countable f).comp (measurable_treeTally Q b e x)
  have hu : (∫⁻ t, f (treeTally Q b e x t) ∂Ord.law p 5) = ∫⁻ T, v T ∂μ := (hp.lintegral_comp hm).symm
  rw [hu,← setLIntegral_univ,← responseEvent_cover,lintegral_iUnion (measurableSet_responseEvent p) responseEvent_disjoint]
  apply tsum_congr; intro a
  let g (Y : Descendants a.1) := f (responseTally Q b e x a Y)
  have he : (∫⁻ T in responseEvent a, v T ∂μ) =
      ∫⁻ T in responseEvent a, g (pendingFields (childFrontier a.1) T) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_responseEvent p a),ae_restrict_of_ae (finite_forest_ae p 1)] with T hT ht
    exact congrArg f (responseTally_actual Q b e x a T hT (ht 0)).symm
  rw [he,response_lintegral p a g ((measurable_of_countable f).comp (measurable_responseTally _ _ _ _ _))]
  congr 1
  rw [childSites,forestAverage_ofFn]
  apply lintegral_congr; intro T
  simp only [g,responseTally,treeTally_asTrees]

/-- The successive inspection identity for any pending list and nonnegative test.
On each branch the previously unselected roots keep their original product law. -/
theorem forestAverage_inspect (p : CriticalOffspring) {Q} (b e x : Site 5) (xs : List (Site 5))
    (f : Tally Q → ℝ≥0∞) :
    forestAverage p Q b e (x::xs) f =
      ∑' a : Response, forestLaw p 1 (responseEvent a) *
        forestAverage p Q b e (childSites x a ++ xs) (fun s ↦ f (parentTally Q b e x a.2 + s)) := by
  rw [forestAverage,inspect_root p b e x (fun v ↦ forestAverage p Q b e xs (fun s ↦ f (v+s)))]
  simp only [forestAverage_append,add_assoc]

end BRW.Simplified.Exploration
