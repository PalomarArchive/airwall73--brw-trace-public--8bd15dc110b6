module

public import BRW.MergedWalkMaximum
import all BRW.MergedMarkov

@[expose] public section

/-! Expected quadratic variation of a bounded excessive function along
a countable Markov trajectory. The estimate is uniform under clipping. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
open private integrate_step from BRW.MergedMarkov

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  {P : Kernel V V} [IsMarkovKernel P] (o : V) {f : V → ℝ}

structure Excessive (P : Kernel V V) (f : V → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  average : ∀ x, (∫⁻ y, ENNReal.ofReal (f y) ∂P x) ≤ ENNReal.ofReal (f x)

def jump (f : V → ℝ) (n : ℕ) (w : ℕ → V) :=
  ENNReal.ofReal ((f (w (n+1)) - f (w n)) ^ 2)

def rest (f : V → ℝ) (x : V) := ENNReal.ofReal ((1 - f x) ^ 2)

def factor (f : V → ℝ) (x : V) := ENNReal.ofReal (2 * (1 - f x))

theorem measurable_jump (f : V → ℝ) (n : ℕ) : Measurable (jump f n) := by
  have hm := measurable_of_countable f
  unfold jump
  fun_prop

omit [MeasurableSingletonClass V] [Countable V] [IsMarkovKernel P] in
theorem Excessive.identity (h : Excessive P f) (w : ℕ → V) (n : ℕ) :
    jump f n w + rest f (w n) + factor f (w n) * ENNReal.ofReal (f (w n)) =
      rest f (w (n+1)) + factor f (w n) * ENNReal.ofReal (f (w (n+1))) := by
  have h₁ := (h.bounds (w n)).1
  have h₂ := (h.bounds (w (n+1))).1
  have hp : 0 ≤ 2 * (1 - f (w n)) := mul_nonneg (by norm_num) (sub_nonneg.mpr
    (h.bounds _).2)
  unfold jump rest factor
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hp h₁),
    ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hp h₂)]
  congr 1
  ring

theorem Excessive.step (h : Excessive P f) (n : ℕ) :
    (∫⁻ w, jump f n w ∂law P o) + (∫⁻ w, rest f (w n) ∂law P o) ≤
      ∫⁻ w, rest f (w (n+1)) ∂law P o := by
  let a (x : V) := ENNReal.ofReal (f x)
  let b (w : ℕ → V) := factor f (w n)
  have hs : (∫⁻ w, b w * a (w (n+1)) ∂law P o) ≤ ∫⁻ w, b w * a (w n) ∂law P o :=
    (integrate_step P o n (fun z ↦ factor f (z ⟨n,mem_Iic.mpr le_rfl⟩)) a).trans_le
      (lintegral_mono fun w ↦ mul_le_mul_right (h.average (w n)) _)
  have hf : (∫⁻ w, b w * a (w n) ∂law P o) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ _ : ℕ → V, ENNReal.ofReal 2 ∂law P o) (by simp)
    refine lintegral_mono fun w ↦ ?_
    have ha := h.bounds (w n)
    change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sub_nonneg.mpr ha.2))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f (w n))])
  have hr (m) : Measurable (fun w : ℕ → V ↦ rest f (w m)) :=
    (measurable_of_countable (rest f)).comp (measurable_pi_apply m)
  refine (ENNReal.add_le_add_iff_right hf).mp ?_
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← lintegral_add_left (measurable_jump ..),
    ← lintegral_add_left (show Measurable (fun w ↦ jump f n w + rest f (w n))
      from (measurable_jump ..).add (hr n)),← lintegral_add_left (hr (n+1))]
  exact (lintegral_congr fun w ↦ h.identity w n).le

def variation (f : V → ℝ) (w : ℕ → V) := ∑' n, jump f n w

theorem Excessive.mean (h : Excessive P f) :
    (∫⁻ w, variation f w ∂law P o) ≤ 1 := by
  rw [show variation f = fun w ↦ ∑' n, jump f n w from rfl,
    lintegral_tsum (fun n ↦ (measurable_jump f n).aemeasurable),ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  let R (n : ℕ) := ∫⁻ w, rest f (w n) ∂law P o
  have hr (n : ℕ) : (∑ k ∈ range n, ∫⁻ w, jump f k w ∂law P o) ≤ R n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_comm]
      exact (add_le_add le_rfl ih).trans (h.step o n)
  refine (hr N).trans (le_trans (lintegral_mono (g := fun _ ↦ 1) ?_) (by simp))
  intro w
  have hb := h.bounds (w N)
  exact ENNReal.ofReal_le_one.mpr (by nlinarith)

end BRW.Merged.WalkTrace
