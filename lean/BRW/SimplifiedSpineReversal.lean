module

public import BRW.SimplifiedPairPrefixes

@[expose] public section

/-! Address permutations for reversing the path to a distinguished exit in
an ordered tree. Each spine vertex keeps its other children in their old
slots. Coordinates below the exit are included to allow reindexing the full
product space of ordinary fields. -/

noncomputable section
open scoped Classical
namespace BRW.Simplified

/-- A word first separates from the selected path at a particular slot, or continues below its endpoint. -/
inductive SpineAddress (path : List ℕ)
  | side (before : List ℕ) (slot : ℕ) (after tail : List ℕ)
      (split : path = before ++ slot :: after) (diverges : tail.head? ≠ some slot)
  | below (tail : List ℕ)

namespace SpineAddress

/-- The original particle address represented by these coordinates. -/
def word {v : List ℕ} : SpineAddress v → List ℕ
  | .side l _ _ t _ _ => l ++ t
  | .below t => v ++ t

/-- Restore the initial common child slot after classifying a descendant. -/
def prepend {v : List ℕ} (k : ℕ) : SpineAddress v → SpineAddress (k::v)
  | .side l s r t h hn => .side (k::l) s r t (by simp [h]) hn
  | .below t => .below t

/-- Split at the first different child index; ending at a path vertex counts as a split there. -/
def locate : (v w : List ℕ) → SpineAddress v
  | [], w => .below w
  | k::v, [] => .side [] k v [] rfl (by simp)
  | k::v, j::w => if h : j=k then prepend k (locate v w)
      else .side [] k v (j::w) rfl (by simpa using h)

/-- Prepending a common slot also prepends it to the reconstructed word. -/
theorem word_prepend {v : List ℕ} (k : ℕ) (s : SpineAddress v) :
    (s.prepend k).word = k :: s.word := by cases s <;> rfl

/-- Splitting an address and reading it back returns the original word. -/
theorem word_locate (v w : List ℕ) : (locate v w).word = w := by
  induction v generalizing w with
  | nil => rfl
  | cons k v ih =>
    cases w with
    | nil => rfl
    | cons j w =>
      by_cases h : j=k
      · subst j; simp [locate,word_prepend,ih]
      · simp [locate,h,word]

/-- A split inside a side branch or at a path vertex is recovered at exactly its prescribed slot. -/
theorem locate_side (l r t : List ℕ) (s : ℕ) (h : t.head? ≠ some s) :
    locate (l++s::r) (l++t) = .side l s r t rfl h := by
  induction l with
  | nil =>
    cases t with
    | nil => rfl
    | cons j t =>
      have hn : j≠s := by simpa using h
      simp [locate,hn]
  | cons k l ih => simp [locate,ih,prepend]

/-- An address below the endpoint has no earlier split. -/
theorem locate_below (v t : List ℕ) : locate v (v++t) = .below t := by
  induction v with
  | nil => rfl
  | cons k v ih => simp [locate,ih,prepend]

/-- Reversing the sequence of path vertices carries each side branch with its owner. -/
def flip {v : List ℕ} : SpineAddress v → SpineAddress v.reverse
  | .side l s r t h hn => .side r.reverse s l.reverse t (by simp [h,List.append_assoc]) hn
  | .below t => .below t

end SpineAddress

/-- Address of a particle after rerooting at the owner of a distinguished exit. -/
def reverseAddress (v w : List ℕ) : List ℕ := ((SpineAddress.locate v w).flip).word

/-- Explicit action on all untouched child subtrees and their path vertices. -/
theorem reverseAddress_side (l r t : List ℕ) (s : ℕ) (h : t.head? ≠ some s) :
    reverseAddress (l++s::r) (l++t) = r.reverse++t := by
  rw [reverseAddress,SpineAddress.locate_side _ _ _ _ h]; rfl

/-- The distinguished exit and its unused descendants move to the reversed path. -/
theorem reverseAddress_below (v t : List ℕ) : reverseAddress v (v++t) = v.reverse++t := by
  rw [reverseAddress,SpineAddress.locate_below]; rfl

/-- Reversing again along the reversed path restores every address, including unused coordinates. -/
theorem reverseAddress_inverse (v w : List ℕ) : reverseAddress v.reverse (reverseAddress v w) = w := by
  obtain ⟨s,hs⟩ : ∃ s : SpineAddress v, s.word=w := ⟨_,SpineAddress.word_locate v w⟩
  subst w
  cases s with
  | below t => simp [SpineAddress.word,reverseAddress_below]
  | side l k r t h hn =>
    subst v
    change reverseAddress _ (reverseAddress (l++k::r) (l++t)) = l++t
    rw [reverseAddress_side _ _ _ _ hn,show (l++k::r).reverse=r.reverse++k::l.reverse by simp [List.append_assoc],
      reverseAddress_side _ _ _ _ hn,List.reverse_reverse]

/-- The reversible change of vertex addresses as a permutation of the ordinary field coordinates. -/
def reverseAddressEquiv (v : List ℕ) : Equiv.Perm (List ℕ) where
  toFun := reverseAddress v
  invFun := reverseAddress v.reverse
  left_inv := reverseAddress_inverse v
  right_inv w := by simpa using reverseAddress_inverse v.reverse w

end BRW.Simplified
