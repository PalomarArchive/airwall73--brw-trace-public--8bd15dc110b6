module

public import BRW.MergedWalkTraceKernel
public import BRW.MergedBoundedTests

@[expose] public section

/-! Dec23 §§1.1 and 1.4. Recurrence of simple random walk on the
simple trace of a transient Markov chain. The outer measure is the
law of the original trajectory, the inner measure is a fresh walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical
namespace BRW.Merged.WalkTrace
open Markov
variable {V : Type*} {w : ℕ → V}

theorem cost_le (hw : Escapes w) (f : V → ℝ) (D : Finset (Edge w)) :
    ENNReal.ofReal (∑ e ∈ D, (graph hw).c e *
      (graph hw).grad (fun x ↦ f x.val) e ^ 2) ≤ variation f w := by
  have he (e : Edge w) : ENNReal.ofReal ((graph hw).c e *
      (graph hw).grad (fun x ↦ f x.val) e ^ 2) = jump f e.val w := by
    simp only [Network.grad,graph,atTime,jump,one_mul]
    rw [sub_sq_comm]
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ ↦ mul_nonneg
    ((graph hw).pos e).le (sq_nonneg _)]
  simp_rw [he]
  let i : Edge w ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have h := ENNReal.sum_le_tsum (D.map i) (f := fun n ↦ jump f n w)
  rw [sum_map] at h
  exact h

theorem bounded (hw : Escapes w) (h : Tests w) : (graph hw).BoundedTests := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C,hC,fun S ↦ ?_⟩
  obtain ⟨f,hf,hz,hv⟩ := ht (S.image Subtype.val)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz
  refine ⟨fun x ↦ f x.val,(range N).image (atTime w),
    fun x hx ↦ hf _ (mem_image_of_mem _ hx),?_,fun D ↦ ?_⟩
  · rintro ⟨x,n,rfl⟩ hn
    exact hN n (le_of_not_gt fun h ↦ hn (mem_image.mpr ⟨n,mem_range.mpr h,rfl⟩))
  · exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp ((cost_le hw f D).trans hv)

variable [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

def Recurrent (w : ℕ → V) :=
  ∃ hw : Escapes w, walkLaw (neighbors hw) (atTime w 0) (returns (atTime w 0)) = 1

theorem recurrence (hw : Escapes w) (h : Tests w) : Recurrent w := by
  let x := atTime w 0
  have hr : (graph hw).returnProb (active hw) x = 1 := by
    refine le_antisymm prob_le_one (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨J,hj,hf⟩ := ((graph hw).flow_criterion (active hw) x).mp hlt
    exact (bounded hw h).no_flow hj hf
  simp only [Network.returnProb,step] at hr
  exact ⟨hw,hr⟩

theorem chain_trace (P : Kernel V V) [IsMarkovKernel P] (o : V)
    (h : ∀ y, law P o (returnsInfinitelyOften y) = 0) :
    ∀ᵐ w ∂law P o, Recurrent w := by
  obtain ⟨g,hg⟩ := exists_fades P o h
  exact hg.tests.mono fun _ hw ↦ recurrence hw.1 hw.2

end BRW.Merged.WalkTrace
