module

public import BRW.MergedWalkStop
import all BRW.OrdinaryStopping
import all BRW.OrdinaryPoint

@[expose] public section

/-! The infinite-time Green identity at first entrance, §5.2.
The discarded part is bounded by the full time tail of the Green
series, rather than by an asymptotic stopping-time assumption. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Walk
open BRW.Ord (stop)
open private stop_spec stop_mem from BRW.OrdinaryStopping
open private green_real from BRW.OrdinaryPoint

variable {d : ℕ} [NeZero d]

theorem green_after_time (x y : Site d) (m : ℕ) :
    (∫⁻ w, srwGreen (atTime x w m) y ∂law d) =
      ∑' n : ℕ, srwMass (n+m) x y := by
  rw [← lintegral_map (measurable_of_countable (fun z ↦ srwGreen z y))
    (measurable_time x m),lintegral_countable']
  have he (z : Site d) :
      ((law d).map (fun w ↦ atTime x w m)) {z} = srwMass m x z := by
    rw [Measure.map_apply (measurable_time x m) (measurableSet_singleton _)]
    exact at_time_mass x z m
  simp only [he,srwGreen,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n ↦ by
    simp_rw [mul_comm (srwMass n _ y)]
    rw [srwMass_add,add_comm]

def hit (x : Site d) (A : Set (Site d)) (w : Stream d) := ∃ n, atTime x w n ∈ A

def entryValue (x y : Site d) (A : Set (Site d)) (w : Stream d) :=
  if h : ∃ n, atTime x w n ∈ A then srwGreen (atTime x w (Nat.find h)) y else 0

def paid (x y : Site d) (A : Set (Site d)) (m : ℕ) (w : Stream d) :=
  if atTime x w (capped {z | x+z ∈ A} w m) ∈ A then
    srwGreen (atTime x w (capped {z | x+z ∈ A} w m)) y else 0

theorem measurable_paid (x y : Site d) (A : Set (Site d)) (m : ℕ) :
    Measurable (paid x y A m) := by
  let B := {z | x+z ∈ A}
  let f (u : Fin m → Dir d) := if x+pos u (stop B u) ∈ A then
    srwGreen (x+pos u (stop B u)) y else 0
  have he : paid x y A m = f ∘ prefixWord m := by
    funext w
    exact congrArg (fun z ↦ if z ∈ A then srwGreen z y else 0)
      (word_position w x (stop_spec B (prefixWord m w)).1).symm
  rw [he]
  exact (measurable_of_countable f).comp (prefix_law m).measurable

theorem paid_eq (x y : Site d) (A : Set (Site d)) (m : ℕ) (w : Stream d) :
    paid x y A m w = if ∃ n ≤ m, atTime x w n ∈ A then entryValue x y A w else 0 := by
  let B := {z | x+z ∈ A}
  let u := prefixWord m w
  let k := stop B u
  have hk : k ≤ m := (stop_spec B u).1
  change (if atTime x w k ∈ A then srwGreen (atTime x w k) y else 0) = _
  split
  · rename_i he
    have h : ∃ n, atTime x w n ∈ A := ⟨k,he⟩
    have e : Nat.find h = k := by
      refine le_antisymm (Nat.find_min' h he) (le_of_not_gt fun hn ↦ ?_)
      apply (stop_spec B u).2.2 _ hn
      change x + pos (prefixWord m w) _ ∈ A
      rw [word_position w x (hn.le.trans hk)]
      exact Nat.find_spec h
    rw [ite_eq_left (show ∃ n ≤ m, atTime x w n ∈ A from ⟨k,hk,he⟩),
      entryValue,dite_eq_left h,e]
  · rename_i he
    refine (ite_eq_right (fun (h : ∃ n ≤ m, atTime x w n ∈ A) ↦ ?_)).symm
    obtain ⟨i,hi,hi'⟩ := h
    rw [← word_position w x hk] at he
    apply he
    refine stop_mem (A := B) (u := u) ⟨i,hi,?_⟩
    change x + pos (prefixWord m w) i ∈ A
    rw [word_position w x hi]
    exact hi'

theorem green_entry (hd : 3 ≤ d) (x y : Site d) (A : Set (Site d)) (hy : y ∈ A) :
    srwGreen x y = ∫⁻ w, entryValue x y A w ∂law d := by
  let B := {z | x + z ∈ A}
  have hy' : y-x ∈ B := by simpa [B] using hy
  have eq (w : Stream d) : entryValue x y A w = ⨆ m, paid x y A m w := by
    apply le_antisymm
    · by_cases h : ∃ n, atTime x w n ∈ A
      · obtain ⟨n,hn⟩ := h
        exact le_iSup_of_le n (by rw [paid_eq,ite_eq_left (show ∃ k ≤ n, atTime x w k ∈ A
          from ⟨n,le_rfl,hn⟩)])
      · rw [entryValue,dite_eq_right h]
        exact bot_le
    · refine iSup_le fun m ↦ ?_
      rw [paid_eq]
      split <;> first | exact le_rfl | exact bot_le
  have mono : Monotone (paid x y A) := by
    intro m n h w
    rw [paid_eq,paid_eq]
    split
    · rename_i hm
      obtain ⟨i,hi,h'⟩ := hm
      rw [ite_eq_left (show ∃ k ≤ n, atTime x w k ∈ A from ⟨i,hi.trans h,h'⟩)]
    · exact bot_le
  simp_rw [eq]
  rw [lintegral_iSup (measurable_paid x y A) mono]
  refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
  · conv_lhs => rw [srwGreen, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m ↦ le_iSup_of_le m ?_
    have he := (ENNReal.summable (f := fun n ↦ srwMass (n+m) x y)).sum_add_tsum_nat_add'
      (f := fun n ↦ srwMass n x y) (k := m)
    change (∑ i ∈ range m, srwMass i x y) + (∑' n : ℕ, srwMass (n+m) x y) =
        srwGreen x y at he
    have hf : srwGreen x y ≠ ⊤ := by rw [green_real hd]; exact ENNReal.ofReal_ne_top
    have ht : (∑' n : ℕ, srwMass (n+m) x y) ≠ ⊤ :=
      (ENNReal.add_ne_top.mp (show (∑ i ∈ range m, srwMass i x y) +
        (∑' n : ℕ, srwMass (n+m) x y) ≠ ⊤ by rw [he]; exact hf)).2
    apply ENNReal.le_of_add_le_add_right ht
    rw [he,← green_after_time,← lintegral_add_left (measurable_paid ..)]
    refine (capped_green x y B hy' m).symm.le.trans (lintegral_mono fun w ↦ ?_)
    rw [paid]
    split
    · exact le_self_add
    · rename_i h
      have h' : pos (prefixWord m w) (stop B (prefixWord m w)) ∉ B := by
        change x + pos (prefixWord m w) _ ∉ A
        rw [word_position w x (stop_spec B (prefixWord m w)).1]
        exact h
      rw [zero_add,capped,(stop_spec B (prefixWord m w)).2.1.resolve_right h']
  · refine le_trans (lintegral_mono fun w ↦ ?_) (capped_green x y B hy' m).le
    rw [paid]
    split <;> first | exact le_rfl | exact bot_le

theorem hit_bound (hd : 3 ≤ d) (x y : Site d) (A : Set (Site d)) (hy : y ∈ A)
    (c : ℝ≥0∞) (hc : ∀ z ∈ A, c ≤ srwGreen z y) :
    law d {w | hit x A w} * c ≤ srwGreen x y := by
  have h : MeasurableSet {w | hit x A w} := by
    simp only [hit,Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun n ↦ (measurable_time x n) (Set.to_countable A).measurableSet)
  rw [green_entry hd x y A hy,← lintegral_indicator_one h,
    ← lintegral_mul_const _ (measurable_one.indicator h)]
  apply lintegral_mono
  intro w
  change {w | hit x A w}.indicator (1 : Stream d → ℝ≥0∞) w * c ≤ entryValue x y A w
  by_cases hw : hit x A w
  · rw [Set.indicator_of_mem (show w ∈ {w | hit x A w} from hw),Pi.one_apply,one_mul,
      entryValue,dite_eq_left (show ∃ n, atTime x w n ∈ A from hw)]
    exact hc _ (Nat.find_spec hw)
  · rw [Set.indicator_of_notMem (show w ∉ {w | hit x A w} from hw),zero_mul]
    exact bot_le

end BRW.Merged.Walk
