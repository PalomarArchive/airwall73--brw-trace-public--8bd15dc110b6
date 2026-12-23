module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-! Dec23 §1.4. A single probability law on edge subsets from the
limits of all finite inclusion probabilities. Missing edges are then
handled by subtraction, without any independence assumption. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace BRW.Merged.UST
variable {E : Type*}

def fixes (S : Finset E) (b : Bool) : Set (E → Bool) :=
  {x | ∀ e ∈ S, x e = b}

def pattern (S T : Finset E) : Set (E → Bool) :=
  fixes S true ∩ fixes T false

theorem clopen (S : Finset E) (b : Bool) : IsClopen (fixes S b) := by
  have h : fixes S b = ⋂ e ∈ S, (fun x : E → Bool ↦ x e) ⁻¹' {b} := by
    ext; simp [fixes]
  rw [h]
  exact isClopen_biInter_finset fun e _ ↦
    (isClopen_discrete {b}).preimage (continuous_apply e)

theorem absent (S T : Finset E) (e : E) :
    pattern S (insert e T) = pattern S T \ pattern (insert e S) T := by
  ext x
  cases he : x e <;> simp [pattern,fixes,he]

variable [Countable E]

def prob (μ : ProbabilityMeasure (E → Bool)) (S T : Finset E) :=
  (μ : Measure (E → Bool)).real (pattern S T)

theorem difference (μ : ProbabilityMeasure (E → Bool)) (S T : Finset E) (e : E) :
    prob μ S (insert e T) = prob μ S T - prob μ (insert e S) T := by
  unfold prob
  rw [absent]
  have h : pattern (insert e S) T ⊆ pattern S T :=
    fun _ hx ↦ ⟨fun a ha ↦ hx.1 a (Finset.mem_insert_of_mem ha),hx.2⟩
  exact measureReal_sdiff h ((clopen _ _).inter (clopen _ _)).isOpen.measurableSet

theorem limit (μ : ℕ → ProbabilityMeasure (E → Bool))
    (h : ∀ S, ∃ r, Tendsto (fun n ↦ prob (μ n) S ∅) atTop (𝓝 r)) :
    ∃ ν : ProbabilityMeasure (E → Bool), ∀ S T,
      Tendsto (fun n ↦ prob (μ n) S T) atTop (𝓝 (prob ν S T)) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let ν := (F.map μ).lim
  have hv : Tendsto μ F (𝓝 ν) := (F.map μ).le_nhds_lim
  refine ⟨ν,fun S T ↦ ?_⟩
  induction T using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨r,hr⟩ := h S
    have ht : Tendsto (fun n ↦ prob (μ n) S ∅) F (𝓝 (prob ν S ∅)) := by
      have hp : IsClopen (pattern S ∅) := (clopen _ _).inter (clopen _ _)
      have hc := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hv hp
      simp only [prob,ProbabilityMeasure.measureReal_eq_coe_coeFn]
      exact NNReal.continuous_coe.tendsto _ |>.comp hc
    rwa [← tendsto_nhds_unique (hr.mono_left (Ultrafilter.of_le atTop)) ht]
  | @insert e T _ ih =>
    simp_rw [difference]
    exact (ih S).sub (ih (insert e S))

end BRW.Merged.UST
