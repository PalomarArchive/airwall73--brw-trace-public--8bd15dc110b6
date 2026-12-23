module

public import BRW.SimplifiedForestBalance
public import BRW.SimplifiedBushLaw
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofOrdinaryRadiusTail

@[expose] public section

/-! Statistics of the actual finite ordinary trees inspected in Lemma 5.2.
The size coordinate supplies a finite inspection horizon on a set of full
measure. The other two coordinates retain all box visits and bond avoidance. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration
open BRW.Five (avoids crosses subtree listAtRoot)
open private measurableSet_avoids avoids_iff_children tsum_root_split from BRW.ProofEmptyBondOccupation
open BRW.Ord (childSample)
open private mem_ordinaryTree_cons from BRW.ProofOrdinaryRadiusTail

/-- Statistics of a finite forest, including whether the entire forest avoids the bond. -/
@[ext] structure Tally (Q : Finset (Site 5)) where
  size : ℕ
  counts : Q → ℕ
  clear : Bool
  deriving Countable

/-- Every set of finite tallies is measurable. -/
instance instMeasurableSpaceTally {Q} : MeasurableSpace (Tally Q) := ⊤

/-- Countable response statistics have the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceTally {Q} : DiscreteMeasurableSpace (Tally Q) := ⟨fun _ ↦ trivial⟩

/-- The empty forest has zero visits and avoids the bond. -/
instance instZeroTally {Q} : Zero (Tally Q) := ⟨⟨0,0,true⟩⟩

/-- Pool the statistics of two forests. -/
instance instAddTally {Q} : Add (Tally Q) := ⟨fun a b ↦ ⟨a.size+b.size,a.counts+b.counts,a.clear && b.clear⟩⟩

/-- Pool the visits and sizes of disjoint trees and test avoidance in every tree. -/
instance instAddCommMonoidTally {Q} : AddCommMonoid (Tally Q) where
  zero_add a := Tally.ext (Nat.zero_add _) (zero_add _) (Bool.true_and _)
  add_zero a := Tally.ext (Nat.add_zero _) (add_zero _) (Bool.and_true _)
  add_assoc a b c := Tally.ext (Nat.add_assoc ..) (add_assoc ..) (Bool.and_assoc ..)
  add_comm a b := Tally.ext (Nat.add_comm ..) (add_comm ..) (Bool.and_comm ..)
  nsmul := nsmulRec

/-- Total number of actual particles, allowing infinity on exceptional samples. -/
def progeny (t : Ord.Sample 5) : ℝ≥0∞ :=
  ∑' w : List ℕ, if w ∈ ordinaryTree t.1 then 1 else 0

/-- Total progeny is measurable on the original ordinary fields. -/
theorem measurable_progeny : Measurable progeny := by
  exact Measurable.tsum fun w ↦ Measurable.ite
    (measurable_fst (measurableSet_mem_ordinaryTree w)) measurable_const measurable_const

/-- Read the natural count from the extended-real occupation on finite genealogies. -/
def natCount (a : ℝ≥0∞) : ℕ := ⌊a.toReal⌋₊

/-- Count members of a set using the extended nonnegative counting series. -/
def setCount {α : Type*} (s : Set α) : ℝ≥0∞ := ∑' w : α, if w ∈ s then 1 else 0

/-- Counting a finite set with the counting series recovers its natural count exactly. -/
theorem natCount_indicator {α : Type*} (s : Set α) (hs : s.Finite) :
    (natCount (setCount s) : ℝ≥0∞) = setCount s := by
  unfold setCount
  have he : (∑' w : α, if w ∈ s then (1:ℝ≥0∞) else 0) = (hs.toFinset.card : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := hs.toFinset) (fun w hw ↦ ite_eq_right (fun h ↦ hw (hs.mem_toFinset.mpr h)))]
    calc
      _ = ∑ _ ∈ hs.toFinset, (1:ℝ≥0∞) := sum_congr rfl fun w hw ↦ ite_eq_left (hs.mem_toFinset.mp hw)
      _ = _ := by simp
  simp [he,natCount]

/-- On an ordinary sample of finite size every visit count is a finite natural number. -/
theorem natCount_visits (t : Ord.Sample 5) (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) (x w : Site 5) :
    (natCount (Ord.visits x w t) : ℝ≥0∞) = Ord.visits x w t :=
  by
    let s := {v : List ℕ | v ∈ (ordinaryTree t.1 : Set (List ℕ)) ∧ position x t.2 v = w}
    have he : Ord.visits x w t = setCount s := by
      apply tsum_congr; intro v
      by_cases h : v ∈ s <;> simp only [s,Set.mem_ofPred_eq] at h ⊢ <;> simp [h]
    rw [he]
    exact natCount_indicator s (ht.subset (fun _ h ↦ h.1))

/-- Removing the first particle leaves precisely its actual child trees. -/
theorem progeny_children (t : Ord.Sample 5) :
    progeny t = 1 + ∑ j ∈ range (t.1 []), progeny (childSample t j) := by
  unfold progeny
  rw [← listAtRoot.tsum_eq,tsum_root_split,ENNReal.tsum_prod']
  simp only [show listAtRoot (.inl ()) = [] from rfl,
    show ∀ j v, listAtRoot (.inr (j,v)) = j::v from fun _ _ ↦ rfl,
    root_mem_ordinaryTree,ite_true]
  congr 1
  rw [tsum_eq_sum (s := range (t.1 []))]
  · apply sum_congr rfl
    intro j hj
    apply tsum_congr; intro w
    by_cases hw : w ∈ ordinaryTree (fun u ↦ t.1 (j::u)) <;> simp [mem_ordinaryTree_cons,mem_range.mp hj,childSample,hw]
  · intro j hj
    apply ENNReal.tsum_eq_zero.mpr; intro w
    exact ite_eq_right (fun h ↦ hj (mem_range.mpr ((mem_ordinaryTree_cons t.1 j w).mp h).1))

/-- The actual subtree below any live child of a finite tree is finite. -/
theorem finite_child (t : Ord.Sample 5) (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite)
    (j : ℕ) (hj : j < t.1 []) : (ordinaryTree (childSample t j).1 : Set (List ℕ)).Finite := by
  apply (ht.preimage (f := List.cons j) List.cons_injective.injOn).subset
  intro w hw
  exact (mem_ordinaryTree_cons t.1 j w).mpr ⟨hj,hw⟩

/-- The size, occupation and avoidance statistics read from one ordinary sample. -/
def treeTally (Q : Finset (Site 5)) (b e x : Site 5) (t : Ord.Sample 5) : Tally Q :=
  ⟨natCount (progeny t),fun w ↦ natCount (Ord.visits x w t),decide (t ∈ avoids b e x)⟩

/-- All finite-forest statistics used by the stopping rule are measurable. -/
theorem measurable_treeTally (Q : Finset (Site 5)) (b e x : Site 5) : Measurable (treeTally Q b e x) := by
  apply measurable_to_countable'
  intro a
  have hnat : Measurable natCount := ENNReal.measurable_toReal.nat_floor
  have hm : Measurable (fun t : Ord.Sample 5 ↦ fun w : Q ↦ natCount (Ord.visits x w t)) :=
    Measurable.of_eval fun w ↦ hnat.comp (Ord.measurable_visits _ _)
  have hd : Measurable (fun t : Ord.Sample 5 ↦ decide (t ∈ avoids b e x)) :=
    by
    have eqn : (fun t : Ord.Sample 5 ↦ decide (t ∈ avoids b e x)) =
        (fun t ↦ if t ∈ avoids b e x then true else false) := by funext t; split_ifs <;> simp_all
    rw [eqn]
    exact Measurable.ite (measurableSet_avoids b e x) measurable_const measurable_const
  change MeasurableSet {t | treeTally Q b e x t = a}
  simp only [Tally.ext_iff]
  exact (measurableSet_eq_fun (hnat.comp measurable_progeny) measurable_const).inter
    ((measurableSet_eq_fun hm measurable_const).inter (measurableSet_eq_fun hd measurable_const))

/-- The contribution of the processed parent, including its newly inspected child steps. -/
def parentTally (Q : Finset (Site 5)) (b e x : Site 5) {k : ℕ} (ds : Fin k → Dir 5) : Tally Q :=
  ⟨1,fun w ↦ if x=w.val then 1 else 0,decide (∀ i, ¬ crosses b e x (x+dirVec (ds i)))⟩

/-- A tally sum is clear exactly when every term is clear. -/
theorem tally_sum_clear {Q : Finset (Site 5)} {ι : Type*} (s : Finset ι) (f : ι → Tally Q) :
    (∑ i ∈ s, f i).clear = true ↔ ∀ i ∈ s, (f i).clear = true := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i s hi ih =>
    rw [sum_insert hi]
    change ((f i).clear && (∑ j ∈ s, f j).clear) = true ↔ _
    simp [ih]

/-- Sizes and occupation counts add coordinatewise under pooling. -/
theorem tally_sum_counts {Q : Finset (Site 5)} {ι : Type*} (s : Finset ι) (f : ι → Tally Q) :
    (∑ i ∈ s, f i).size = ∑ i ∈ s, (f i).size ∧
    ∀ w, (∑ i ∈ s, f i).counts w = ∑ i ∈ s, (f i).counts w := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨rfl,fun _ ↦ rfl⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact ⟨congrArg ((f i).size + ·) ih.1,fun w ↦ congrArg ((f i).counts w + ·) (ih.2 w)⟩

/-- For every finite ordinary tree, inspecting its root keeps its actual child trees,
moves one particle from the remaining progeny and accounts for every crossing. -/
theorem treeTally_children (Q : Finset (Site 5)) (b e x : Site 5) (t : Ord.Sample 5)
    (ht : (ordinaryTree t.1 : Set (List ℕ)).Finite) :
    let k := t.1 []
    let ds (j : Fin k) := t.2 [j.val]
    treeTally Q b e x t = parentTally Q b e x ds +
      ∑ j : Fin k, treeTally Q b e (x+dirVec (ds j)) (childSample t j) := by
  dsimp only
  let f (j : Fin (t.1 [])) := treeTally Q b e (x+dirVec (t.2 [j.val])) (childSample t j)
  have hs := tally_sum_counts univ f
  apply Tally.ext
  · change natCount (progeny t) = 1 + (∑ j, f j).size
    rw [hs.1]
    apply Nat.cast_injective (R := ℝ≥0∞)
    push_cast
    rw [show (natCount (progeny t) : ℝ≥0∞) = progeny t from natCount_indicator _ ht,progeny_children,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    exact sum_congr rfl fun j _ ↦ (natCount_indicator _ (finite_child t ht j j.isLt)).symm
  · funext w
    change natCount (Ord.visits x w t) = (if x=w.val then 1 else 0) + (∑ j, f j).counts w
    rw [hs.2]
    apply Nat.cast_injective (R := ℝ≥0∞)
    push_cast
    rw [natCount_visits t ht,visits_children,← Fin.sum_univ_eq_sum_range]
    try simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
    exact sum_congr rfl fun j _ ↦ (natCount_visits _ (finite_child t ht j j.isLt) _ _).symm
  · apply Bool.eq_iff_iff.mpr
    change decide (t ∈ avoids b e x) = true ↔
      (decide (∀ j : Fin (t.1 []), ¬ crosses b e x (x+dirVec (t.2 [j.val]))) && (∑ j, f j).clear) = true
    simp only [decide_eq_true_eq,Bool.and_eq_true,tally_sum_clear,mem_univ,forall_true_left,f,treeTally]
    rw [avoids_iff_children]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j j.isLt).1,fun j ↦ (h j j.isLt).2⟩,
      fun h j hj ↦ ⟨h.1 ⟨j,hj⟩,h.2 ⟨j,hj⟩⟩⟩

end BRW.Simplified.Exploration
