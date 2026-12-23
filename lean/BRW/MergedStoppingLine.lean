module

public import BRW.MergedGreenEntry
import all BRW.OrdinaryStopping

@[expose] public section

/-! First entrances on the whole tree. The stopping line is the
increasing limit of the generation cutoffs in §3.1. The extra event
is tested on the complete subtree rooted at each entrant. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Walk
open Ord
open BRW.Ord (walkSegment tail)
open private tail_double tail_dyadic from BRW.OrdinaryStopping
variable {d : ℕ} [NeZero d]

theorem hit_sup (x : Site d) (A : Set (Site d)) :
    law d {w | hit x A w} = ⨆ m, hitBy x A m := by
  let E (m : ℕ) := {w | ∃ i ≤ m, atTime x w i ∈ A}
  have he : {w | hit x A w} = ⋃ m, E m := by
    ext w
    exact ⟨fun ⟨i,hi⟩ ↦ Set.mem_iUnion.mpr ⟨i,i,le_rfl,hi⟩,fun h ↦ by
      obtain ⟨_,i,_,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i,hi⟩⟩
  have hm : Monotone E := by
    rintro m n h w ⟨i,hi,h'⟩
    exact ⟨i,hi.trans h,h'⟩
  rw [he,hm.measure_iUnion]
  apply iSup_congr
  intro m
  rw [hitBy,← (time_law x m).measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  congr 1
  ext w
  constructor
  · rintro ⟨i,hi,h'⟩
    refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_⟩
    change x + pos (prefixWord m w) i ∈ A
    rw [word_position w x hi]
    exact h'
  · rintro ⟨i,hi⟩
    refine ⟨i.val,Nat.le_of_lt_succ i.isLt,?_⟩
    rw [← word_position w x (Nat.le_of_lt_succ i.isLt)]
    exact hi

def stopped (x : Site d) (A : Set (Site d)) (t : Sample d) :=
  ⨆ m, entrantsBy x A m t

def marked (x : Site d) (A : Set (Site d)) (B : Set (Sample d)) (t : Sample d) :=
  ⨆ m, markedEntrantsBy x A m B t

theorem stopped_mean (p : CriticalOffspring) (x : Site d) (A : Set (Site d)) :
    (∫⁻ t, stopped x A t ∂Ord.law p d) = law d {w | hit x A w} := by
  have hm : Monotone (entrantsBy x A) := fun _ _ h t ↦
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun _ _ _ ↦ bot_le)
  rw [hit_sup,show stopped x A = fun t ↦ ⨆ m, entrantsBy x A m t from rfl,
    lintegral_iSup (measurable_entrantsBy x A) hm]
  exact iSup_congr (firstEntrance_mean p x A)

theorem marked_mean (p : CriticalOffspring) (x : Site d) (A : Set (Site d))
    {B : Set (Sample d)} (hB : MeasurableSet B) :
    (∫⁻ t, marked x A B t ∂Ord.law p d) = law d {w | hit x A w} * Ord.law p d B := by
  have hm : Monotone (fun m ↦ markedEntrantsBy x A m B) := fun _ _ h t ↦
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun _ _ _ ↦ bot_le)
  unfold marked
  rw [hit_sup,lintegral_iSup (fun m ↦ measurable_markedEntrantsBy x A m B hB) hm,
    ENNReal.iSup_mul]
  exact iSup_congr fun m ↦ markedEntrantsBy_mean p x A m B hB

theorem descendant_bound (p : CriticalOffspring) (x : Site d) (A : Set (Site d))
    {B U : Set (Sample d)} (hB : MeasurableSet B) (hU : MeasurableSet U)
    (h : ∀ t ∈ U, ∃ k, ∃ w : Generation k, t ∈ entrance x A w ∧ subtree w.val t ∈ B) :
    Ord.law p d U ≤ law d {w | hit x A w} * Ord.law p d B := by
  rw [← marked_mean p x A hB,← lintegral_indicator_one hU]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ U
  · rw [Set.indicator_of_mem ht,Pi.one_apply]
    obtain ⟨k,w,h₁,h₂⟩ := h t ht
    refine le_iSup_of_le k ?_
    unfold markedEntrantsBy
    refine le_trans ?_ (single_le_sum (fun _ _ ↦ bot_le) (mem_range.mpr (Nat.lt_succ_self k)))
    refine le_trans ?_ (ENNReal.le_tsum w)
    rw [Set.indicator_of_mem (show t ∈ entrance x A w ∩ subtree w.val ⁻¹' B from ⟨h₁,h₂⟩),
      Pi.one_apply]
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

theorem doubling (p : CriticalOffspring) {C : ℝ} (hC : 0 < C)
    (hs : ∀ n : ℕ, ordinaryLaw p (ordinaryReachesHeight n) ≤ ENNReal.ofReal (C / (1+n))) :
    let ω (r : ℝ) := (Ord.law p d {t | ENNReal.ofReal r ≤ radius t}).toReal
    (∀ r : ℕ, 0 < r → ω (2*r) ≤ 8*C/(r:ℝ)^2 + ω r / 8) ∧
    ∀ n : ℕ, ω (2^n) ≤ (64*C+1)/(2^n:ℝ)^2 :=
  ⟨tail_double p hC hs,tail_dyadic p hC hs⟩

end BRW.Merged.Walk
