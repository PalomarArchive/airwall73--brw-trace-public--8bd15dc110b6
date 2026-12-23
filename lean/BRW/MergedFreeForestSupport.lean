module

public import BRW.MergedForestApproximation

@[expose] public section

/-! Dec23 §1.4. Verification of the forest and spanning properties
directly through finite tests. A closed finite component or a cycle is
detectable in a finite set of labels. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace BRW.Merged.UST
variable {V E : Type*} {G : Network V E} {A : Finset V}

theorem restrict_same {T : Finset (G.internal A)} {x y : A}
    (h : G.Same (T.map (G.forget A)) x.val y.val) : (G.induced A).Same T x y := by
  intro B hb
  let D (z : V) := ∃ v : A, v.val = z ∧ B v
  have hd (v : A) : D v.val ↔ B v :=
    ⟨fun ⟨w,he,hw⟩ ↦ (Subtype.ext he : w = v) ▸ hw,fun hv ↦ ⟨v,rfl,hv⟩⟩
  have hf : G.Flat (T.map (G.forget A)) D := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact (hd ((G.induced A).ends f).1).trans
      ((hb _ hf).trans (hd ((G.induced A).ends f).2).symm)
  exact (hd x).symm.trans ((h D hf).trans (hd y))

theorem forget_forest {T : Finset (G.internal A)} (ht : (G.induced A).Forest T) :
    G.Forest (T.map (G.forget A)) := by
  intro e he hs
  obtain ⟨f,hf,rfl⟩ := mem_map.mp he
  let : DecidableEq (G.internal A) := fun a b ↦ Classical.propDecidable (a = b)
  rw [← map_erase] at hs
  exact ht _ hf (restrict_same hs)

def crossing (G : Network V E) (U : Finset V) : Finset E :=
  (G.edgesAt U).filter fun e ↦ ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U)

theorem hit_cut {T : Finset (G.internal A)} (ht : (G.induced A).Spans T)
    {U : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hu : x ∈ U) (hv : y ∉ U) :
    ∃ e ∈ crossing G U, record G A T e = true := by
  by_contra! hn
  have hf : (G.induced A).Flat T (fun z ↦ z.val ∈ U) := by
    intro e he
    change (G.ends e.val).1 ∈ U ↔ (G.ends e.val).2 ∈ U
    by_contra hc
    have hm : e.val ∈ crossing G U := mem_filter.mpr
      ⟨(G.mem_edgesAt U e.val).mpr (by tauto),hc⟩
    have hp : e.val ∈ T.map (G.forget A) := mem_map.mpr ⟨e,he,rfl⟩
    simpa [record,hp] using hn _ hm
  exact hv ((ht ⟨x,hx⟩ ⟨y,hy⟩ _ hf).mp hu)

variable [Countable E]

theorem null_test (h : (G.induced A).Connected) {S T : Finset E}
    (hn : ∀ F, (G.induced A).Tree F → record G A F ∉ pattern S T) :
    prob (law G A h) S T = 0 := by
  have hs : MeasurableSet (pattern S T) :=
    ((clopen _ _).inter (clopen _ _)).isOpen.measurableSet
  have hr : Measurable (record G A) := measurable_of_finite _
  change (Measure.map (record G A) ((G.induced A).treePMF h).toMeasure
    (pattern S T)).toReal = 0
  rw [Measure.map_apply hr hs]
  suffices hz : ((G.induced A).treePMF h).toMeasure
      (record G A ⁻¹' pattern S T) = 0 by rw [hz,ENNReal.toReal_zero]
  apply (PMF.toMeasure_apply_eq_zero_iff _ (hs.preimage hr)).mpr
  refine Set.disjoint_left.mpr fun F hf hm ↦ hn F ?_ hm
  rw [← Network.mem_trees]
  by_contra hF
  exact hf (show (G.induced A).treePMF h F = 0 from ite_eq_right hF)

end BRW.Merged.UST
