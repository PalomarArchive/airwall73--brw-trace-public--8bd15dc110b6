module

public import BRW.MergedWalkTraceEdges

@[expose] public section

/-! The transition on the simple trace is uniform among distinct
neighbours, even when the original trajectory has holding times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical
namespace BRW.Merged.WalkTrace
variable {V : Type*} {w : ℕ → V} (hw : Escapes w)

def neighbors (x : Site w) : Finset (Site w) :=
  ((graph hw).inc x).image ((graph hw).other x)

theorem mem_neighbors (x y : Site w) :
    y ∈ neighbors hw x ↔ x ≠ y ∧ ∃ n, key w n = s(x.val,y.val) := by
  rw [← adj hw]
  exact mem_image

theorem active : (graph hw).Active := by
  intro x
  have hex : ∃ n, w n = x.val ∧ w (n+1) ≠ x.val := by
    by_contra! h
    obtain ⟨m,hm⟩ := x.property
    obtain ⟨n,hn,he⟩ := ((hw x.val).and (eventually_ge_atTop m)).exists
    apply hn
    clear hn
    induction n,he using Nat.le_induction with
    | base => exact hm
    | succ n _ ih => exact h n ih
  obtain ⟨n,hn,he⟩ := hex
  have ha : (graph hw).Adj x (atTime w (n+1)) := by
    apply (adj hw ..).mpr
    refine ⟨fun h ↦ he (congrArg Subtype.val h.symm),n,?_⟩
    rw [key,hn]
    rfl
  obtain ⟨e,hem,_⟩ := ha
  exact ⟨e,hem⟩

theorem incident_key (x : Site w) (e : Edge w) (he : e ∈ (graph hw).inc x) :
    key w e.val = s(x.val,((graph hw).other x e).val) := by
  rw [Network.other]
  apply Sym2.eq_iff.mpr
  split
  · rename_i h
    exact Or.inl ⟨congrArg Subtype.val h,rfl⟩
  · rename_i h
    exact Or.inr ⟨rfl,congrArg Subtype.val (((graph hw).mem_inc x e).mp he |>.resolve_left h)⟩

theorem distinct (x : Site w) :
    Set.InjOn ((graph hw).other x) ↑((graph hw).inc x) := by
  intro e he f hf h
  apply keys_inj
  rw [incident_key hw _ _ he,incident_key hw _ _ hf,h]

theorem volume (x : Site w) :
    (graph hw).volume x = ((neighbors hw x).card : ℝ) := by
  rw [neighbors,card_image_of_injOn (distinct hw x)]
  simp [Network.volume,graph]

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem step : (graph hw).step (active hw) = neighborKernel (neighbors hw) := by
  apply Kernel.ext
  intro x
  change (∑ e ∈ (graph hw).inc x, ENNReal.ofReal ((graph hw).c e / (graph hw).volume x) •
    Measure.dirac ((graph hw).other x e)) = (neighborStep (neighbors hw) x).toMeasure
  have hn : (neighbors hw x).Nonempty := (active hw x).image _
  have hp := (graph hw).volume_pos (active hw) x
  have hc (e) : (graph hw).c e = 1 := rfl
  simp_rw [hc]
  rw [← sum_image (distinct hw x) (f := fun y ↦ ENNReal.ofReal (1 / (graph hw).volume x) •
    Measure.dirac y)]
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.finsetSum_apply,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    neighborStep,dite_eq_left hn,PMF.uniformOfFinset_apply,one_div,ENNReal.ofReal_inv_of_pos hp,
    volume,ENNReal.ofReal_natCast]
  simp [Measure.smul_apply,Set.indicator_apply,neighbors]

end BRW.Merged.WalkTrace
