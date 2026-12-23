module

public import BRW.MergedFirstStep
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import all BRW.MergedFirstStep

@[expose] public section

/-! Dec23 §1.4. Positive excessive functions on countable chains.
Restart the trajectory calculation at any deterministic time. For a
transient path the mean probability of a later hit tends to zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Classical Topology
namespace BRW.Merged.WalkTrace
open Markov
open BRW.Merged.Markov (continueStep)
open private atExit_prob atExit_zero from BRW.MergedFirstStep

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (P : Kernel V V) [IsMarkovKernel P] (o : V)

theorem restart {U A : Set V} (hd : Disjoint U A) (n : ℕ) :
    (∫⁻ w, law P (w n) (before U A 0) ∂law P o) = law P o (before U A n) := by
  have h (x : V) (m : ℕ) : law P x (before U A m) = ∑' k, law P x (atExit U A m k) :=
    measure_iUnion (exit_disjoint hd m) (measurable_atExit U A m)
  simp_rw [h]
  have hm (k : ℕ) : Measurable (fun w : ℕ → V ↦ law P (w n) (atExit U A 0 k)) :=
    (measurable_of_countable (fun x ↦ law P x (atExit U A 0 k))).comp (measurable_pi_apply n)
  rw [lintegral_tsum (fun k ↦ (hm k).aemeasurable)]
  refine tsum_congr fun k ↦ ?_
  simp_rw [atExit_zero]
  exact (atExit_prob ..).symm

def hit (y x : V) := law P x (before {y}ᶜ {y} 0)

theorem hit_origin (y : V) : hit P y y = 1 := by
  rw [hit,before_out _ _ (by simp),ite_eq_left (Set.mem_singleton y)]

theorem hit_average (y x : V) : (∫⁻ z, hit P y z ∂P x) ≤ hit P y x := by
  unfold hit
  rw [← first_step P x disjoint_compl_left]
  by_cases h : x = y
  · subst x
    exact prob_le_one.trans_eq (hit_origin P y).symm
  · exact (before_zero P x (by simpa using h) (by simpa using h)).symm.le

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem late {n : ℕ} {w : ℕ → V} {y : V} :
    w ∈ before {y}ᶜ {y} n ↔ ∃ m ≥ n, w m = y := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := mem_before.mp h
    exact ⟨n+k,by omega,hk⟩
  · rintro ⟨m,hm,hy⟩
    have he : ∃ k, w (n+k) = y := ⟨m-n,by rwa [Nat.add_sub_of_le hm]⟩
    exact mem_before.mpr ⟨Nat.find he,fun i hi ↦ Nat.find_min he hi,Nat.find_spec he⟩

theorem hit_mean_limit (y : V) (ht : law P o (returnsInfinitelyOften y) = 0) :
    Tendsto (fun n ↦ ∫⁻ w, hit P y (w n) ∂law P o) atTop (𝓝 0) := by
  have ha : Antitone (before {y}ᶜ {y}) := by
    intro n m h w hw
    obtain ⟨k,hk,he⟩ := late.mp hw
    exact late.mpr ⟨k,h.trans hk,he⟩
  have he : (⋂ n, before {y}ᶜ {y} n) = returnsInfinitelyOften y := by
    ext w
    simp [late,returnsInfinitelyOften]
  simp_rw [hit,restart P o disjoint_compl_left]
  rw [← ht,← he]
  exact tendsto_measure_iInter_atTop (fun _ ↦ (measurable_before ..).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩

structure Fades (g : V → ℝ≥0∞) : Prop where
  pos : ∀ x, 0 < g x
  bounded : ∀ x, g x ≤ 1
  excess : ∀ x, (∫⁻ y, g y ∂P x) ≤ g x
  decay : Tendsto (fun n ↦ ∫⁻ w, g (w n) ∂law P o) atTop (𝓝 0)

end BRW.Merged.WalkTrace
