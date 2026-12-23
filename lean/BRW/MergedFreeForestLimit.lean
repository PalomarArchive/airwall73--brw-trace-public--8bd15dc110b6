module

public import BRW.MergedFreeForestSupport

@[expose] public section

/-! The free limit is supported on forests meeting every nontrivial
finite vertex cut. These properties hold for the same sample. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace BRW.Merged.UST
variable {V E : Type*} [Countable E] {G : Network V E} {A : ℕ → Finset V}
  {ν : ProbabilityMeasure (E → Bool)}

def SpanningForest (G : Network V E) (X : E → Bool) :=
  (∀ F : Finset E, X ∈ fixes F true → G.Forest F) ∧
  ∀ U : Finset V, U.Nonempty → (∃ y, y ∉ U) → ∃ e ∈ crossing G U, X e = true

def Converges (ha : Grows G A) (ν : ProbabilityMeasure (E → Bool)) :=
  ∀ S T, Tendsto (fun n ↦ prob (ha.draw n) S T) atTop (𝓝 (prob ν S T))

theorem Converges.avoid {ha : Grows G A} (h : Converges ha ν) {S T : Finset E}
    (hn : ∀ᶠ n in atTop, ∀ F, (G.induced (A n)).Tree F →
      record G (A n) F ∉ pattern S T) :
    ∀ᵐ X ∂(ν : Measure (E → Bool)), X ∉ pattern S T := by
  have hz : Tendsto (fun n ↦ prob (ha.draw n) S T) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn] with n hh
    exact (null_test (ha.connected n) hh).symm
  have hp : prob ν S T = 0 := tendsto_nhds_unique (h S T) hz
  rw [ae_iff]
  simp only [not_not,Set.ofPred_mem_eq]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hp

theorem Converges.forest {ha : Grows G A} (h : Converges ha ν) (S : Finset E) :
    ∀ᵐ X ∂(ν : Measure (E → Bool)), X ∈ fixes S true → G.Forest S := by
  by_cases hs : G.Forest S
  · exact Eventually.of_forall fun _ _ ↦ hs
  have hn : ∀ᵐ X ∂(ν : Measure (E → Bool)), X ∉ pattern S ∅ := by
    apply h.avoid
    refine Eventually.of_forall fun n T ht hm ↦ hs ((forget_forest ht.2).mono ?_)
    intro e he
    simpa [record] using hm.1 e he
  exact hn.mono fun X hx hm ↦ False.elim (hx ⟨hm,by simp [fixes]⟩)

theorem Converges.cross {ha : Grows G A} (h : Converges ha ν) (U : Finset V)
    (hu : U.Nonempty) (hy : ∃ y, y ∉ U) :
    ∀ᵐ X ∂(ν : Measure (E → Bool)), ∃ e ∈ crossing G U, X e = true := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hy
  have hn : ∀ᵐ X ∂(ν : Measure (E → Bool)), X ∉ pattern ∅ (crossing G U) := by
    apply h.avoid
    filter_upwards [ha.cover x,ha.cover y] with n h₁ h₂ T ht hm
    obtain ⟨e,he,hp⟩ := hit_cut ht.1 h₁ h₂ hx hy
    exact Bool.false_ne_true ((hm.2 e he).symm.trans hp)
  filter_upwards [hn] with X hX
  by_contra! hfalse
  exact hX ⟨by simp [fixes],by simpa [fixes] using hfalse⟩

theorem Converges.support [Countable V] {ha : Grows G A} (h : Converges ha ν) :
    ∀ᵐ X ∂(ν : Measure (E → Bool)), SpanningForest G X := by
  refine (ae_all_iff.mpr h.forest).and (ae_all_iff.mpr fun U ↦ ?_)
  by_cases hu : U.Nonempty
  · by_cases hy : ∃ y, y ∉ U
    · exact (h.cross U hu hy).mono fun _ h _ _ ↦ h
    · exact Eventually.of_forall fun _ _ h ↦ (hy h).elim
  · exact Eventually.of_forall fun _ h ↦ (hu h).elim

end BRW.Merged.UST
