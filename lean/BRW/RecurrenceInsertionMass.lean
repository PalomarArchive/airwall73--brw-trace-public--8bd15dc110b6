module

public import BRW.RecurrenceInsertionGadget
public import BRW.CuttingStatement

@[expose] public section

/-! Recovering both inputs of a plane insertion and computing its probability
cost. The scaffold contributes a fixed finite list of offspring counts. -/

noncomputable section
open LatticeProb
open scoped ENNReal Classical

namespace BRW.Colonies.Insertion

private def recordAt (c : PlaneColonyCode) (w : List ℕ) : Option (Bool × List (Option ℕ)) :=
  if h : w ∈ c.1 then some (c.2 ⟨w,h⟩) else none

private theorem record_graft_old (k i : ℕ) (c : PlaneColonyCode) (w : List ℕ) :
    recordAt (graft k i c) ([0,0] ++ w) = recordAt c w := by
  change (if h : [0,0] ++ w ∈ graftSet k c then some (read k i c ([0,0] ++ w)) else none) = _
  by_cases h : w ∈ c.1
  · rw [dite_eq_left (mem_graft_old.mpr h), read_old _ _ _ h, recordAt, dite_eq_left h]
  · rw [dite_eq_right (fun hh => h (mem_graft_old.mp hh)), recordAt, dite_eq_right h]

/-- Read the new exit label at the second slot, and read every old record
below the first returning grandchild. -/
theorem graft_injective {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} {c b : PlaneColonyCode}
    (he : graft k i c = graft k j b) : i = j ∧ c = b := by
  have ht := congrArg (fun t => (recordAt t []).map (fun x => x.2[1]?)) he
  have hij : i = j := by
    simpa [recordAt,graft,rootSlots_lookup,show 1 < k by omega] using ht
  refine ⟨hij, ?_⟩
  have hr (w : List ℕ) : recordAt c w = recordAt b w := by
    exact (record_graft_old k i c w).symm.trans
      ((congrArg (fun t => recordAt t ([0,0] ++ w)) he).trans (record_graft_old k j b w))
  rcases c with ⟨s,f⟩
  rcases b with ⟨t,g⟩
  have heq : s = t := by
    ext w
    have hh := hr w
    by_cases hs : w ∈ s <;> by_cases ht : w ∈ t <;> simp [recordAt,hs,ht] at hh ⊢
  subst t
  have hfg : f = g := by
    funext u
    simpa [recordAt,u.property] using hr u.val
  rw [hfg]

private def emptyCode : PlaneColonyCode := ⟨∅, fun _ => (false,[])⟩

private theorem old_not_scaffold (k : ℕ) (w : List ℕ) : [0,0] ++ w ∉ scaffold k := by
  intro h
  have hh : [0,0] ++ w ∈ graftSet k emptyCode := Finset.mem_union_left _ h
  simpa [emptyCode] using (mem_graft_old.mp hh)

private theorem disjoint_old (k : ℕ) (c : PlaneColonyCode) :
    Disjoint (scaffold k) (c.1.image (fun w => [0,0] ++ w)) := by
  apply Finset.disjoint_left.mpr
  rintro _ h hh
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hh
  exact old_not_scaffold _ _ h

def arity (k : ℕ) (w : List ℕ) := if w.length ≤ 1 then k else 0

private theorem read_length_scaffold {k i : ℕ} {c : PlaneColonyCode} {w : List ℕ}
    (hw : w ∈ scaffold k) : (read k i c w).2.length = arity k w := by
  cases w with
  | nil => simp [arity,rootSlots]
  | cons a t =>
    cases t with
    | nil => simp [arity]
    | cons b u =>
      have hn : ¬ (a = 0 ∧ b = 0) := by
        rintro ⟨rfl,rfl⟩
        exact old_not_scaffold k u hw
      simp [read_leaf k i c hn,arity]

/-- The probability factor depends only on `k`, the offspring law and
the dimension. Internal vertices in the scaffold have offspring `k`
at generations zero and one, and offspring zero at generation two. -/
def insertionCost (p : CriticalOffspring) (d k : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ (scaffold k).card * (2*d : ℝ≥0∞)⁻¹ ^ ((scaffold k).card+1) *
    ∏ w ∈ scaffold k, p.μ (arity k w)

theorem insertionCost_pos (p : CriticalOffspring) (d k : ℕ) (hk : 0 < p.μ k) :
    0 < insertionCost p d k := by
  apply pos_iff_ne_zero.mpr
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_
  · exact ENNReal.inv_ne_zero.mpr (by finiteness)
  · exact ENNReal.inv_ne_zero.mpr (by finiteness)
  · apply Finset.prod_ne_zero_iff.mpr
    intro w _
    unfold arity
    split
    · exact hk.ne'
    · exact (Cut.leaf_probability_pos p).ne'

theorem insertionCost_ne_top (p : CriticalOffspring) (d k : ℕ) [NeZero d] :
    insertionCost p d k ≠ ∞ := by
  unfold insertionCost
  have hd : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top <;> apply ENNReal.pow_ne_top <;>
      apply ENNReal.inv_ne_top.mpr <;> simp [hd]
  · exact ENNReal.prod_ne_top fun w _ => p.μ.apply_ne_top _

private theorem prod_graft (p : CriticalOffspring) (k i : ℕ) (c : PlaneColonyCode) :
    (∏ u : (graft k i c).1, p.μ ((graft k i c).2 u).2.length) =
      (∏ w ∈ scaffold k, p.μ (arity k w)) * ∏ u : c.1, p.μ (c.2 u).2.length := by
  let f (w : List ℕ) := p.μ (read k i c w).2.length
  change (∏ u : graftSet k c, f u.val) = _
  rw [Finset.prod_coe_sort, graftSet, Finset.prod_union (disjoint_old ..)]
  congr 1
  · exact Finset.prod_congr rfl fun w hw => congrArg p.μ (read_length_scaffold hw)
  · rw [Finset.prod_image (fun a _ b _ hab => List.append_cancel_left hab)]
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun w _ => congrArg p.μ (congrArg (fun t => t.2.length) (read_old k i c w.property))

/-- The additional step count is one more than the number of scaffold
vertices, since one labelled exit is added. -/
theorem weight_graft (p : CriticalOffspring) (d k i : ℕ) {I J : Finset ℕ} {c : PlaneColonyCode}
    (hi : I.card = J.card+1) (hj : J.Nonempty) (hc : c.1.Nonempty) :
    PlaneColonyCode.weight d p I (graft k i c) =
      insertionCost p d k * PlaneColonyCode.weight d p J c := by
  have hsize : (graft k i c).1.card = (scaffold k).card + c.1.card := by
    change (graftSet k c).card = _
    rw [graftSet, Finset.card_union_of_disjoint (disjoint_old ..),
      Finset.card_image_of_injective _ (fun a b h => List.append_cancel_left h)]
  have hpow : (scaffold k).card + c.1.card + I.card - 2 =
      (scaffold k).card + 1 + (c.1.card + J.card - 2) := by
    have := Finset.card_pos.mpr hj
    have := Finset.card_pos.mpr hc
    omega
  simp only [PlaneColonyCode.weight, hsize,hpow,pow_add,prod_graft,insertionCost]
  ac_rfl

end BRW.Colonies.Insertion
