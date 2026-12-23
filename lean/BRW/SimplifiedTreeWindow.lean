module

public import BRW.SimplifiedSegmentCode

@[expose] public section

/-! Read the retained cut-edge record of §3 from a random labelled spanning
tree without choosing a measurable enumeration of its infinite ray. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace BRW.Simplified.Segment
variable {V E Ω : Type*}

/-- Adjacency in the realized tree after deleting one labelled edge. -/
def deletedAdj (ends : E → V × V) (tree : E → Prop) (f : E) (x y : V) : Prop :=
  ∃ g, g ≠ f ∧ tree g ∧ (ends g = (x,y) ∨ ends g = (y,x))

/-- Root component of the realized tree with f deleted, using arbitrary
finite walks with all other tree edges in their original incidences. -/
def cutComponent (root : V) (ends : E → V × V) (tree : E → Prop) (f : E) : Set V :=
  {v | Relation.ReflTransGen (deletedAdj ends tree f) root v}

/-- An adjacency path of exactly n steps from a specified vertex. -/
def atDistance (adj : V → V → Prop) (root : V) : ℕ → V → Prop
  | 0, v => root = v
  | n+1, v => ∃ w, atDistance adj root n w ∧ adj w v

/-- Finite connectivity is the countable union of the exact walk lengths. -/
theorem reachable_iff_length (adj : V → V → Prop) (x y : V) :
    Relation.ReflTransGen adj x y ↔ ∃ k, atDistance adj x k y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ h ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,_,hk,h⟩
  · rintro ⟨k,hk⟩
    induction k generalizing y with
    | zero => obtain rfl := hk; exact .refl
    | succ k ih =>
      obtain ⟨w,hw,he⟩ := hk
      exact (ih w hw).tail he

/-- Root-component membership is measurable for any random countable
labelled graph whose individual tree-edge and endpoint tests are measurable. -/
theorem measurableSet_cutComponent [Countable V] [Countable E] [MeasurableSpace Ω]
    (root : V) (ends : Ω → E → V × V) (tree : Ω → E → Prop)
    (ht : ∀ g, MeasurableSet {ω | tree ω g}) (he : ∀ g xy, MeasurableSet {ω | ends ω g = xy}) (f : E) (v : V) :
    MeasurableSet {ω | v ∈ cutComponent root (ends ω) (tree ω) f} := by
  have ha (x y : V) : MeasurableSet {ω | deletedAdj (ends ω) (tree ω) f x y} := by
    simp only [deletedAdj,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_or]
    exact MeasurableSet.iUnion fun g ↦ (MeasurableSet.const _).inter
      ((ht g).inter ((he g (x,y)).union (he g (y,x))))
  have hn (k : ℕ) (w : V) : MeasurableSet {ω | atDistance (deletedAdj (ends ω) (tree ω) f) root k w} := by
    induction k generalizing w with
    | zero => exact MeasurableSet.const _
    | succ k ih =>
      simp only [atDistance,Set.ofPred_exists,Set.ofPred_and]
      exact MeasurableSet.iUnion fun z ↦ (ih z).inter (ha z w)
  change MeasurableSet {ω | Relation.ReflTransGen (deletedAdj (ends ω) (tree ω) f) root v}
  simp only [reachable_iff_length,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k ↦ hn k v

/-- Delete the candidate label itself and read the actual finite root
component before scoring it. Only free, present tree edges are included. -/
def treeCode (root : V) (ends : E → V × V) (tree free : E → Prop) (B : Finset V)
    (inc : V → Finset E) (score : Finset V → ℝ) (s t : ℝ) : Finset (Finset V × E) :=
  (windowPairs B inc).filter fun q ↦ tree q.2 ∧ free q.2 ∧
    cutComponent root ends tree q.2 = (q.1 : Set V) ∧ s < score q.1 ∧ score q.1 ≤ t

/-- The code built directly from random tree edges is measurable. No
measurability of a ray, ranking of cuts, or deterministic window size is required. -/
theorem measurable_treeCode [Countable V] [Countable E] [MeasurableSpace Ω]
    (root : V) (ends : Ω → E → V × V) (tree free : Ω → E → Prop) (B : Ω → Finset V)
    (inc : Ω → V → Finset E) (score : Ω → Finset V → ℝ) (s t : ℝ)
    (ht : ∀ g, MeasurableSet {ω | tree ω g}) (hf : ∀ g, MeasurableSet {ω | free ω g})
    (he : ∀ g xy, MeasurableSet {ω | ends ω g = xy})
    (hB : Measurable B) (hi : ∀ v, Measurable (inc · v)) (hs : ∀ A, Measurable (score · A)) :
    Measurable (fun ω ↦ treeCode root (ends ω) (tree ω) (free ω) (B ω) (inc ω) (score ω) s t) := by
  apply measurable_finset_iff.mpr; intro q
  have hC (v : V) : MeasurableSet {ω | v ∈ cutComponent root (ends ω) (tree ω) q.2 ↔ v ∈ q.1} := by
    have h := measurableSet_cutComponent root ends tree ht he q.2 v
    by_cases hv : v ∈ q.1
    · simpa only [hv,iff_true] using h
    · simpa only [hv,iff_false,Set.compl_ofPred] using h.compl
  have hA : MeasurableSet {ω | cutComponent root (ends ω) (tree ω) q.2 = (q.1 : Set V)} := by
    simp only [Set.ext_iff,Set.ofPred_forall]
    exact MeasurableSet.iInter hC
  apply measurableSet_setOfPred.mp
  simp only [treeCode,mem_filter,Set.ofPred_and]
  exact ((measurable_windowPairs hB hi) (measurableSet_mem_finset q)).inter ((ht q.2).inter
    ((hf q.2).inter (hA.inter ((measurableSet_lt measurable_const (hs q.1)).inter (measurableSet_le (hs q.1) measurable_const)))))

/-- Deleting an edge whose root component is finite must cut any injective
infinite ray from the root. This works with separately labelled parallel bonds. -/
theorem on_ray_of_component_finite (root : V) (ends : E → V × V) (tree : E → Prop)
    (v : ℕ → V) (edge : ℕ → E) (h0 : v 0 = root) (hv : Function.Injective v)
    (ht : ∀ n, tree (edge n)) (hj : ∀ n, ends (edge n) = (v n,v (n+1)) ∨ ends (edge n) = (v (n+1),v n))
    (f : E) (hfin : (cutComponent root ends tree f).Finite) : ∃ n, edge n = f := by
  by_contra! h
  have hmem (n : ℕ) : v n ∈ cutComponent root ends tree f := by
    induction n with
    | zero => rw [h0]; exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail ⟨edge n,h n,ht n,hj n⟩
  exact Set.infinite_univ ((hfin.preimage hv.injOn).subset (fun n _ ↦ hmem n))

/-- On a one-ended spanning tree with the root sides marked along the ray,
the measurable deletion code is exactly the ray code, sample by sample. -/
theorem treeCode_eq_rayCode (root : V) (ends : E → V × V) (tree free : E → Prop)
    (v : ℕ → V) (edge : ℕ → E) (mark : ℕ → Option (Finset V)) (B : Finset V)
    (inc : V → Finset E) (score : Finset V → ℝ) (s t : ℝ) (h0 : v 0 = root)
    (hv : Function.Injective v) (ht : ∀ n, tree (edge n))
    (hj : ∀ n, ends (edge n) = (v n,v (n+1)) ∨ ends (edge n) = (v (n+1),v n))
    (hf : ∀ n, free (edge n) ↔ ∃ A, mark n = some A)
    (hm : ∀ n A, mark n = some A → cutComponent root ends tree (edge n) = (A : Set V)) :
    treeCode root ends tree free B inc score s t = rayCode B inc mark edge score s t := by
  ext q
  simp only [treeCode,rayCode,mem_filter]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨_,hfree,hcomp,hs,ht'⟩
    obtain ⟨n,hn⟩ := on_ray_of_component_finite root ends tree v edge h0 hv ht hj q.2 (hcomp ▸ q.1.finite_toSet)
    obtain ⟨A,ha⟩ := (hf n).mp (hn ▸ hfree)
    have hA := (hm n A ha).symm.trans ((congrArg (cutComponent root ends tree) hn).trans hcomp)
    exact ⟨hs,ht',n,ha.trans (congrArg some (Finset.coe_injective hA)),hn⟩
  · rintro ⟨hs,ht',n,hn,he⟩
    exact ⟨he ▸ ht n,he ▸ (hf n).mpr ⟨_,hn⟩,he ▸ hm n _ hn,hs,ht'⟩

end BRW.Simplified.Segment
