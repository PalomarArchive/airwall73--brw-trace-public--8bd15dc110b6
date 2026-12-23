module

public import BRW.MergedMarkMass

@[expose] public section

/-! Dec23 §8.3. A measurable inverse transform for the mark set.
The interval of the empty set starts at zero. On null boundary
points outside all half-open intervals use the empty set. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace BRW.Merged.Uniform

abbrev Marks := Finset ℕ

def rank (J : Marks) : ℕ := if J = ∅ then 0 else Encodable.encode J + 1

theorem rank_injective : Function.Injective rank := by
  intro I J
  by_cases hi : I = ∅ <;> by_cases hj : J = ∅ <;>
    simp [rank,hi,hj,Encodable.encode_injective.eq_iff]

variable (μ : Measure Marks) [IsProbabilityMeasure μ]

def point (S : Set Marks) : Name :=
  ⟨(μ S).toReal,ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

def bucket (J : Marks) : Set Name :=
  Set.Ico (point μ {I | rank I < rank J}) (point μ {I | rank I ≤ rank J})

theorem width (J : Marks) : volume (bucket μ J) = μ {J} := by
  have hu : {I | rank I ≤ rank J} = {I | rank I < rank J} ∪ {J} := by
    ext I
    simp [le_iff_lt_or_eq,rank_injective.eq_iff,or_comm]
  have hd : Disjoint {I | rank I < rank J} {J} :=
    Set.disjoint_singleton_right.mpr (lt_irrefl (rank J))
  rw [bucket,unitInterval.volume_Ico]
  dsimp only [point]
  rw [hu,measure_union hd (measurableSet_singleton J),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),add_sub_cancel_left,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem ordered {I J : Marks} (h : rank I < rank J) {u : Name} (hu : u ∈ bucket μ I)
    (hv : u ∈ bucket μ J) : False := by
  have hx : point μ {A | rank A ≤ rank I} ≤ point μ {A | rank A < rank J} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ ha ↦ lt_of_le_of_lt ha h)
  exact hu.2.not_ge (hx.trans hv.1)

theorem unique {I J : Marks} {u : Name} (hu : u ∈ bucket μ I) (hv : u ∈ bucket μ J) :
    I = J := by
  rcases lt_trichotomy (rank I) (rank J) with h|h|h
  · exact (ordered μ h hu hv).elim
  · exact rank_injective h
  · exact (ordered μ h hv hu).elim

def draw (u : Name) : Marks :=
  if h : ∃ J, u ∈ bucket μ J then h.choose else ∅

theorem draw_of_mem {J : Marks} {u : Name} (h : u ∈ bucket μ J) : draw μ u = J := by
  have he := (show ∃ I, u ∈ bucket μ I from ⟨J,h⟩)
  rw [draw,dite_eq_left he]
  exact unique μ he.choose_spec h

theorem measurable_draw : Measurable (draw μ) := by
  apply measurable_to_countable'
  intro J
  have he : draw μ ⁻¹' {J} = bucket μ J ∪
      ({u | ¬ ∃ I, u ∈ bucket μ I} ∩ { _u | ∅ = J}) := by
    ext u
    by_cases h : ∃ I, u ∈ bucket μ I
    · have h₁ : u ∈ bucket μ (draw μ u) := by rw [draw,dite_eq_left h]; exact h.choose_spec
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_inter_iff,
        Set.mem_ofPred_eq,h,not_true,false_and,or_false]
      exact ⟨fun e ↦ e ▸ h₁,draw_of_mem μ⟩
    · have hn : u ∉ bucket μ J := fun hu ↦ h ⟨J,hu⟩
      simp [draw,h,hn]
      exact fun _ x hx ↦ h ⟨x,hx⟩
  rw [he]
  have hh : MeasurableSet {u | ∃ I, u ∈ bucket μ I} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun _ ↦ measurableSet_Ico
  exact measurableSet_Ico.union (hh.compl.inter (MeasurableSet.const _))

theorem law : MeasurePreserving (draw μ) volume μ := by
  refine ⟨measurable_draw μ,Eq.symm ?_⟩
  let ν := (volume : Measure Name).map (draw μ)
  have hp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_draw μ).aemeasurable).mpr inferInstance
  have hle (J : Marks) : μ {J} ≤ ν {J} := by
    unfold ν
    rw [← width μ,Measure.map_apply (measurable_draw μ)
      (measurableSet_singleton J)]
    exact measure_mono fun _ h ↦ draw_of_mem μ h
  apply Measure.eq_of_le_of_isProbabilityMeasure (ν := ν)
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [← Measure.tsum_indicator_apply_singleton μ S hS,
    ← Measure.tsum_indicator_apply_singleton ν S hS]
  apply ENNReal.tsum_le_tsum
  intro J
  by_cases hJ : J ∈ S <;> simp [hJ,hle]

theorem empty_first {u : Name} (h : (u:ℝ) < (μ {∅}).toReal) : draw μ u = ∅ := by
  apply draw_of_mem
  have hhi : {I | rank I ≤ rank ∅} = {∅} := by
    ext I
    rw [Set.mem_ofPred_eq,Set.mem_singleton_iff,show rank ∅ = 0 by simp [rank],
      nonpos_iff_eq_zero]
    rw [← show rank ∅ = 0 by simp [rank],rank_injective.eq_iff]
  have hlo : {I | rank I < rank ∅} = ∅ := by simp [rank]
  rw [bucket,hhi,hlo]
  exact ⟨by change (μ ∅).toReal ≤ (u:ℝ); simpa using u.property.1,h⟩

end BRW.Merged.Uniform
