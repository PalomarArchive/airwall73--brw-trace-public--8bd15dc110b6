module

public import BRW.MergedPath
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section

/-! Dec23 §2.1. Incidence lists may be random. To condition the
divergence identity it suffices that each list be observable. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {o : V}

def outList (G : Network V E) (x : V) := (G.inc x).filter fun e ↦ (G.ends e).1 = x
def inList (G : Network V E) (x : V) := (G.inc x).filter fun e ↦ (G.ends e).2 = x

theorem div_lists (G : Network V E) (J : E → ℝ) (x : V) :
    G.div J x = (∑ e ∈ G.outList x, J e) - ∑ e ∈ G.inList x, J e := by
  simp [div,vertexDivergence,cutSign,outList,inList,mul_sub,mul_ite,sum_sub_distrib,sum_filter]

/-- The unconditional assertion for a fixed network requires no countability. -/
theorem path_mean (G : Network V E) (r : Ω → G.Path o)
    (hi : ∀ e, Integrable (fun ω ↦ (r ω).crossings e) μ) :
    G.UnitFlow o (fun e ↦ ∫ ω, (r ω).crossings e ∂μ) := by
  intro x
  rw [G.div_lists]
  have he (ω : Ω) : (∑ e ∈ G.outList x, (r ω).crossings e) -
      (∑ e ∈ G.inList x, (r ω).crossings e) = if x = o then 1 else 0 :=
    (G.div_lists _ _).symm.trans ((r ω).unit x)
  have h := integral_congr_ae (μ := μ) (Eventually.of_forall he)
  rw [integral_sub (integrable_finsetSum _ (fun e _ ↦ hi e))
    (integrable_finsetSum _ (fun e _ ↦ hi e)),
    integral_finsetSum _ (fun e _ ↦ hi e), integral_finsetSum _ (fun e _ ↦ hi e),
    integral_const,probReal_univ,one_smul] at h
  exact h

private theorem cond_sum_on (hm : m ≤ m₀) {B : Set Ω} (hB : MeasurableSet[m] B)
    (P N : Finset E) (f : E → Ω → ℝ) (c : ℝ) (hi : ∀ e, Integrable (f e) μ)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → (∑ e ∈ P, f e ω) - (∑ e ∈ N, f e ω) = c) :
    ∀ᵐ ω ∂μ, ω ∈ B → (∑ e ∈ P, μ[f e | m] ω) - (∑ e ∈ N, μ[f e | m] ω) = c := by
  let g := (∑ e ∈ P, f e) - ∑ e ∈ N, f e
  have hP := integrable_finsetSum' P (fun e _ ↦ hi e)
  have hN := integrable_finsetSum' N (fun e _ ↦ hi e)
  have hu : B.indicator g =ᵐ[μ] B.indicator (fun _ ↦ c) := by
    filter_upwards [h] with ω hω
    by_cases hb : ω ∈ B
    · simpa only [Set.indicator_of_mem hb,g,Pi.sub_apply,Finset.sum_apply] using hω hb
    · simp [hb]
  have he := ((condExp_indicator (hP.sub hN) hB).symm.trans
    (condExp_congr_ae hu)).trans (condExp_indicator (integrable_const c) hB)
  rw [condExp_const hm] at he
  filter_upwards [he,condExp_sub hP hN m,condExp_finsetSum (s := P) (fun e _ ↦ hi e) m,
    condExp_finsetSum (s := N) (fun e _ ↦ hi e) m] with ω hω hs hp hn hb
  rw [Set.indicator_of_mem hb,Set.indicator_of_mem hb,hs,Pi.sub_apply,hp,hn,
    Finset.sum_apply,Finset.sum_apply] at hω
  exact hω

/-- The simultaneous assertion allows the path, observed network and
edge counts to be arbitrarily dependent. The countable labels include
possibly unused names. -/
theorem conditional_unit [Countable V] [Countable E] (hm : m ≤ m₀)
    (G : Ω → Network V E)
    (hG : ∀ x P N, MeasurableSet[m] {ω | (G ω).outList x = P ∧ (G ω).inList x = N})
    (J : Ω → E → ℝ) (hi : ∀ e, Integrable (fun ω ↦ J ω e) μ)
    (hu : ∀ᵐ ω ∂μ, (G ω).UnitFlow o (J ω)) :
    ∀ᵐ ω ∂μ, (G ω).UnitFlow o (fun e ↦ μ[fun t ↦ J t e | m] ω) := by
  apply ae_all_iff.mpr
  intro x
  let B (P N : Finset E) := {ω | (G ω).outList x = P ∧ (G ω).inList x = N}
  let f (e : E) (ω : Ω) := J ω e
  let c : ℝ := if x = o then 1 else 0
  have he : ∀ᵐ ω ∂μ, ∀ P N, ω ∈ B P N →
      (∑ e ∈ P, μ[f e | m] ω) - (∑ e ∈ N, μ[f e | m] ω) = c := by
    refine ae_all_iff.mpr fun P ↦ ae_all_iff.mpr fun N ↦
      cond_sum_on (m₀ := m₀) (m := m) (μ := μ) hm (hG x P N) P N f c hi ?_
    filter_upwards [hu] with ω hω h
    rw [← h.1,← h.2]
    exact ((G ω).div_lists (J ω) x).symm.trans (hω x)
  filter_upwards [he] with ω hω
  rw [div_lists]
  exact hω _ _ ⟨rfl,rfl⟩

end BRW.Merged.Network
