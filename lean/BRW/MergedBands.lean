module

public import BRW.MergedDisplacementLaw
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! Dec23 §1.3. Count the particles whose distance to the nearer
endpoint of the deleted spine edge is between n and 2n, inclusive. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Scale
open Recurrence
open private measurable_bushSize from BRW.ProofContactsGrowLinearly

/-- The first coordinate is the excess distance over n. The second
counts spine edges from the relevant endpoint. True is the infinite side. -/
def band (n : ℕ) (far : Bool) : Finset (ℕ × ℕ) :=
  (range (n+1) ×ˢ range (2*n+1)).filter fun q ↦ q.2 ≤ if far then n+q.1 else n

def idx (n : ℕ) (far : Bool) (q : ℕ × ℕ) := if far then n+1+q.2 else n-q.2

def height (n : ℕ) (q : ℕ × ℕ) := n+q.1-q.2

def onSide (n : ℕ) (far : Bool) (i h : ℕ) : Prop :=
  if far then n < i ∧ n ≤ i-(n+1)+h ∧ i-(n+1)+h ≤ 2*n
  else i ≤ n ∧ n ≤ n-i+h ∧ n-i+h ≤ 2*n

theorem mem_band {n : ℕ} {f : Bool} {q : ℕ × ℕ} :
    q ∈ band n f ↔ q.1 ≤ n ∧ q.2 ≤ if f then n+q.1 else n := by
  simp only [band,mem_filter,mem_product,mem_range]
  cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem onSide_iff (n : ℕ) (f : Bool) (i h : ℕ) :
    onSide n f i h ↔ ∃ q ∈ band n f, idx n f q = i ∧ height n q = h := by
  cases f <;> simp only [onSide,idx,height,mem_band,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · intro hq
      exact ⟨(n-i+h-n,n-i),by dsimp; omega⟩
    · rintro ⟨q,hq⟩
      omega
  · constructor
    · intro hq
      exact ⟨(i-(n+1)+h-n,i-(n+1)),by dsimp; omega⟩
    · rintro ⟨q,hq⟩
      omega

theorem unique_index (n : ℕ) (f : Bool) :
    Set.InjOn (fun q ↦ (idx n f q,height n q)) (band n f : Set _) := by
  intro q hq r hr he
  rw [mem_coe,mem_band] at hq hr
  cases f <;> simp only [idx,height,Prod.mk.injEq,Bool.false_eq_true,ite_false,ite_true] at * <;>
    apply Prod.ext <;> omega

theorem card_band {n : ℕ} (hn : 1 ≤ n) (f : Bool) :
    n^2 ≤ (band n f).card ∧ (band n f).card ≤ 6*n^2 := by
  constructor
  · have h : range n ×ˢ range n ⊆ band n f := by
      intro q hq
      rw [mem_product,mem_range,mem_range] at hq
      rw [mem_band]
      split_ifs <;> omega
    simpa [sq] using card_le_card h
  · refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_product,card_range,card_range]
    nlinarith

def low (p : CriticalOffspring) := min 1 p.variance

def high (p : CriticalOffspring) := max 1 p.variance

theorem low_pos (p : CriticalOffspring) : 0 < low p := lt_min one_pos p.variance_pos

theorem high_finite (p : CriticalOffspring) : high p < ∞ :=
  max_lt ENNReal.one_lt_top p.variance_lt_top

theorem generation_bounds (p : CriticalOffspring) (h : ℕ) :
    low p ≤ generation p h ∧ generation p h ≤ high p := by
  cases h with
  | zero => rw [generation_zero]; exact ⟨min_le_left _ _,le_max_left _ _⟩
  | succ h => rw [generation_pos]; exact ⟨min_le_right _ _,le_max_right _ _⟩

def sideSize (n : ℕ) (f : Bool) (g : KestenSample) :=
  ∑ q ∈ band n f, population (idx n f q) (height n q) g

theorem sideSize_mean (p : CriticalOffspring) {n : ℕ} (hn : 1 ≤ n) (f : Bool) :
    (n : ℝ≥0∞)^2 * low p ≤ ∫⁻ g, sideSize n f g ∂kestenLaw p ∧
    (∫⁻ g, sideSize n f g ∂kestenLaw p) ≤ 6 * (n : ℝ≥0∞)^2 * high p := by
  unfold sideSize
  have hm (i h : ℕ) : Measurable (population i h) := measurable_bushSize i h
  rw [lintegral_finsetSum _ (fun q _ ↦ hm (idx n f q) (height n q))]
  simp_rw [population_mean]
  obtain ⟨hl,hu⟩ := card_band hn f
  constructor
  · refine le_trans ?_ (sum_le_sum fun q _ ↦ (generation_bounds p (height n q)).1)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hl) _
  · refine le_trans (sum_le_sum fun q _ ↦ (generation_bounds p (height n q)).2) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hu) _

theorem length_bounds {n : ℕ} (hn : 1 ≤ n) {q r : ℕ × ℕ}
    (hq : q ∈ band n false) (hr : r ∈ band n true) :
    idx n false q < idx n true r ∧ n ≤ height n q + (idx n true r - idx n false q) + height n r ∧
    height n q + (idx n true r - idx n false q) + height n r ≤ 5*n := by
  rw [mem_band] at hq hr
  simp only [idx,height,Bool.false_eq_true,ite_true,ite_false] at *
  omega

end BRW.Merged.Scale
