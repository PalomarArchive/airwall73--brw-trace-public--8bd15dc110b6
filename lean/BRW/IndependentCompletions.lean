module

public import BRW.CompletedMatching
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-! Complete all bonds independently after fixing the underlying trees. The
left and right terminal types may vary from one bond to the next. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace BRW.Shearer

variable {ι : Type*} {L R : ι → Type*}
  [∀ b, Fintype (L b)] [∀ b, Fintype (R b)]
  [∀ b, DecidableEq (L b)] [∀ b, DecidableEq (R b)]
  (truth : (b : ι) → Finset (L b × R b))

def independentCompletions : Measure ((b : ι) → Finset (L b × R b)) :=
  Measure.infinitePi fun b ↦ conditionedLaw (truth b)

variable (ht : ∀ b, IsMatching (truth b))

include ht in
theorem independentCompletions_probability : IsProbabilityMeasure (independentCompletions truth) := by
  let : ∀ b, IsProbabilityMeasure (conditionedLaw (truth b)) := fun b ↦ conditionedLaw_probability _ (ht b)
  unfold independentCompletions
  infer_instance

include ht in
theorem independentCompletions_map (b : ι) :
    (independentCompletions truth).map (fun M ↦ M b) = conditionedLaw (truth b) := by
  let : ∀ b, IsProbabilityMeasure (conditionedLaw (truth b)) := fun b ↦ conditionedLaw_probability _ (ht b)
  exact Measure.infinitePi_map_eval _ b

include ht in
theorem independentCompletions_indep :
    iIndepFun (fun (b : ι) (M : (j : ι) → Finset (L j × R j)) ↦ M b)
      (independentCompletions truth) := by
  let : ∀ b, IsProbabilityMeasure (conditionedLaw (truth b)) := fun b ↦ conditionedLaw_probability _ (ht b)
  exact iIndepFun_infinitePi (P := fun b ↦ conditionedLaw (truth b))
    (X := fun _ ↦ id) fun _ ↦ measurable_id

theorem conditionedLaw_good {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (t : Finset (α × β)) (h : IsMatching t) :
    ∀ᵐ m ∂conditionedLaw t, IsMatching m ∧ t ⊆ m := by
  classical
  let := conditionedLaw_probability t h
  have keep : ∀ᵐ m ∂conditionedLaw t, t ⊆ m := by
    by_cases hN : 2 ≤ terminalCount α β
    · apply (ae_iff_measure_eq (MeasurableSet.of_discrete (s := {m | t ⊆ m})).nullMeasurableSet).mpr
      simpa using conditionedLaw_contains_true t h hN
    · have hempty : t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x, y⟩ _
        have hL := Fintype.card_pos_iff.mpr (Nonempty.intro x)
        have hR := Fintype.card_pos_iff.mpr (Nonempty.intro y)
        unfold terminalCount at hN
        omega
      simp [hempty]
  exact (conditionedLaw_matching t).and keep

include ht in
theorem independentCompletions_good [Countable ι] :
    ∀ᵐ M ∂independentCompletions truth, ∀ b, IsMatching (M b) ∧ truth b ⊆ M b := by
  apply ae_all_iff.mpr
  intro b
  apply ae_of_ae_map (μ := independentCompletions truth) (f := fun M : (i : ι) → Finset (L i × R i) ↦ M b) (measurable_pi_apply b).aemeasurable
    (p := fun m ↦ IsMatching m ∧ truth b ⊆ m)
  rw [independentCompletions_map truth ht b]
  exact conditionedLaw_good _ (ht b)

end BRW.Shearer
