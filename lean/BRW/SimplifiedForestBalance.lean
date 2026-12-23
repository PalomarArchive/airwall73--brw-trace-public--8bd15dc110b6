module

public import BRW.SimplifiedForestSearch
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofOrdinaryRadiusTail
import all BRW.OrdinaryPoint

@[expose] public section

/-! Conservation of the original forest occupation at a stopping frontier.
The identities hold coordinatewise even for infinite ordinary samples. -/

noncomputable section
open LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Simplified.Exploration
open BRW.Five (listAtRoot)
open private tsum_root_split from BRW.ProofEmptyBondOccupation
open private mem_ordinaryTree_cons from BRW.ProofOrdinaryRadiusTail
open BRW.Ord (childSample)
open private position_cons from BRW.OrdinaryPoint

/-- All visits of an ordinary tree partition into its root visit and the
visits of its actual children, each started after its own incoming step. -/
theorem visits_children (x w : Site 5) (t : Ord.Sample 5) :
    Ord.visits x w t = (if x=w then 1 else 0) +
      ∑ j ∈ range (t.1 []), Ord.visits (x+dirVec (t.2 [j])) w (childSample t j) := by
  have hroot : [] ∈ (ordinaryTree t.1 : Set (List ℕ)) := root_mem_ordinaryTree _
  have hcons (j : ℕ) (v : List ℕ) : j::v ∈ (ordinaryTree t.1 : Set (List ℕ)) ↔
      j < t.1 [] ∧ v ∈ (ordinaryTree (fun u ↦ t.1 (j::u)) : Set (List ℕ)) := mem_ordinaryTree_cons _ _ _
  unfold Ord.visits localTime
  rw [← listAtRoot.tsum_eq,tsum_root_split,ENNReal.tsum_prod']
  simp only [show listAtRoot (.inl ()) = [] from rfl,
    show ∀ j v, listAtRoot (.inr (j,v)) = j::v from fun _ _ ↦ rfl,
    hroot,position_nil,true_and]
  congr 1
  rw [tsum_eq_sum (s := range (t.1 []))]
  · apply sum_congr rfl; intro j hj
    apply tsum_congr; intro v
    simp only [hcons,mem_range.mp hj,true_and,position_cons,childSample]
    by_cases hv : v ∈ (ordinaryTree (fun u ↦ t.1 (j::u)) : Set (List ℕ)) ∧
        position (x+dirVec (t.2 [j])) (fun u ↦ t.2 (j::u)) v = w
    · simp only [hv]
    · simp only [hv,ite_false]
  · intro j hj
    apply ENNReal.tsum_eq_zero.mpr; intro v
    exact ite_eq_right (fun h ↦ hj (mem_range.mpr (((mem_ordinaryTree_cons t.1 j v).mp h.1).1)))

/-- The complete descendant tree still present at an address of the
original sample; the incoming direction stays at the empty word. -/
def treeAt {n : ℕ} (T : Fin n → Ord.Sample 5) (a : Address n) : Ord.Sample 5 :=
  (fun v ↦ (T a.1).1 (a.2++v),fun v ↦ (T a.1).2 (a.2++v))

/-- Total local time in all subtrees on a given pending list. -/
def pendingVisits {n : ℕ} (T : Fin n → Ord.Sample 5) (qs : List (Located n)) (w : Site 5) : ℝ≥0∞ :=
  (qs.map (fun q ↦ Ord.visits q.2 w (treeAt T q.1))).sum

/-- Splitting a pending list simply adds the local times of its parts. -/
theorem pendingVisits_append {n : ℕ} (T : Fin n → Ord.Sample 5) (xs ys : List (Located n)) (w : Site 5) :
    pendingVisits T (xs++ys) w = pendingVisits T xs w + pendingVisits T ys w := by simp [pendingVisits]

/-- Inspecting a particle on the original sample transfers exactly its
own visit from the pending total to the examined visits. -/
theorem pendingVisits_inspect {n : ℕ} (T : Fin n → Ord.Sample 5) (q : Located n) (qs : List (Located n)) (w : Site 5) :
    pendingVisits T (q::qs) w = (if q.2=w then 1 else 0) + pendingVisits T (qs++childrenAt T q) w := by
  rw [pendingVisits_append]
  change Ord.visits q.2 w (treeAt T q.1) + pendingVisits T qs w = _
  rw [visits_children]
  have he : pendingVisits T (childrenAt T q) w = ∑ j ∈ range ((T q.1.1).1 q.1.2),
      Ord.visits (q.2+dirVec ((T q.1.1).2 (q.1.2++[j]))) w (treeAt T (q.1.1,q.1.2++[j])) := by
    simp only [pendingVisits,childrenAt,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Function.comp_apply]
  rw [he]; simp only [treeAt,List.append_nil,childSample,List.append_assoc,List.singleton_append]; ac_rfl

/-- The coordinate of one counted visit, also when the inspected particle
is outside the box. -/
theorem visitAt_coord (Q : Finset (Site 5)) (x : Site 5) (w : Q) :
    visitAt Q x w = if x=w.val then 1 else 0 := by
  by_cases hx : x ∈ Q
  · simp [visitAt,hx,Subtype.ext_iff,eq_comm]
  · have hne : x ≠ w.val := fun he ↦ hx (he ▸ w.property)
    simp [visitAt,hx,hne]

/-- At any finite horizon of the actual stopped round, recorded visits plus
the full occupation of the remaining queue equal the original total. This
includes threshold stops, hits, exhaustion and interrupted searches. -/
theorem runRound_visit_balance {n : ℕ} (T : Fin n → Ord.Sample 5) (Q : Finset (Site 5)) (b e : Site 5) (u : ℝ)
    (k : ℕ) (v : EuclideanSpace ℝ Q) (qs : List (Located n)) (w : Q) (hv : 0 ≤ v w) :
    let out := runRound T Q b e u k v qs
    ENNReal.ofReal (out.1 w) + pendingVisits T out.2.1 w = ENNReal.ofReal (v w) + pendingVisits T qs w := by
  induction k generalizing v qs with
  | zero => rfl
  | succ k ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      let v' := v + visitAt Q q.2
      have hcoord : v' w = v w + (if q.2=w.val then 1 else 0) := by
        change v w + visitAt Q q.2 w = _
        rw [visitAt_coord]
      have hv' : 0 ≤ v' w := by rw [hcoord]; split_ifs <;> linarith
      have hstep : ENNReal.ofReal (v' w)+pendingVisits T (qs++childrenAt T q) w =
          ENNReal.ofReal (v w)+pendingVisits T (q::qs) w := by
        rw [pendingVisits_inspect,hcoord,ENNReal.ofReal_add hv (by split_ifs <;> norm_num)]
        split_ifs <;> simp [add_assoc]
      dsimp only
      simp only [runRound]
      split_ifs
      · rfl
      · exact hstep
      · exact (ih v' _ hv').trans hstep

/-- At the start of the search, the pending list is exactly the original
forest at its supplied root sites, with multiplicities for repeated sites. -/
theorem pendingVisits_roots {n : ℕ} (T : Fin n → Ord.Sample 5) (x : Fin n → Site 5) (w : Site 5) :
    pendingVisits T (List.ofFn (fun i : Fin n ↦ ((i,[]),x i))) w = ∑ i, Ord.visits (x i) w (T i) := by
  simp [pendingVisits,treeAt,List.map_ofFn,List.sum_ofFn,Function.comp_def]

/-- If a search from the initial roots exhausts its queue, the recorded
vector equals all visits of the original forest at every site in the box. -/
theorem runRound_exhausted_visits {n : ℕ} (T : Fin n → Ord.Sample 5) (x : Fin n → Site 5)
    (Q : Finset (Site 5)) (b e : Site 5) (u : ℝ) (k : ℕ) :
    let out := runRound T Q b e u k 0 (List.ofFn (fun i : Fin n ↦ ((i,[]),x i)))
    out.2.1 = [] → ∀ w : Q, ENNReal.ofReal (out.1 w) = ∑ i, Ord.visits (x i) w (T i) := by
  dsimp only
  intro he w
  have h := runRound_visit_balance T Q b e u k 0 (List.ofFn (fun i : Fin n ↦ ((i,[]),x i))) w (by simp)
  dsimp only at h
  rw [he,pendingVisits_roots] at h
  simpa [pendingVisits] using h

end BRW.Simplified.Exploration
