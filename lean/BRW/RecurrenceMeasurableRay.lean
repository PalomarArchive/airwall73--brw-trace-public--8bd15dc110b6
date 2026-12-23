module

public import BRW.RecurrenceObservableGeometry

@[expose] public section

/-! A Borel choice of an infinite simple path in a countable locally finite
graph. The next vertex is the least extension that permits arbitrarily long
finite simple paths. Keeping the choice explicit gives coordinatewise
measurability on the full sample space. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace BRW.Recurrence

variable {Ω : Type*} [MeasurableSpace Ω]

local instance pathListMeasurableSpace : MeasurableSpace (List ℕ) := ⊤
local instance pathListDiscrete : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

theorem firstNat_exists (P : ℕ → Prop) : ∃ n, P n ∨ (¬ ∃ j, P j) ∧ n = 0 := by
  by_cases h : ∃ j, P j
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr ⟨h,rfl⟩⟩

def firstNat (P : ℕ → Prop) := Nat.find (firstNat_exists P)

theorem firstNat_spec (P : ℕ → Prop) (h : ∃ j, P j) : P (firstNat P) :=
  (Nat.find_spec (firstNat_exists P)).elim id (fun a => (a.1 h).elim)

theorem measurable_firstNat (P : Ω → ℕ → Prop) (h : ∀ i, MeasurableSet {z | P z i}) :
    Measurable (fun z => firstNat (P z)) := by
  apply measurable_find fun z => firstNat_exists (P z)
  intro i
  have hm : MeasurableSet {z | ∃ j, P z j} := by
    simp only [Set.ofPred_exists]; exact MeasurableSet.iUnion h
  exact (h i).union (hm.compl.inter (MeasurableSet.const _))

def LongPaths (o : ℕ) (r : ℕ → ℕ → Prop) : Prop := ∀ n, ∃ l, ValidPath o r l ∧ n ≤ l.length

theorem measurableSet_longPaths (o : Ω → ℕ) (r : Ω → ℕ → ℕ → Prop) (ho : Measurable o)
    (hr : ∀ a b, MeasurableSet {z | r z a b}) : MeasurableSet {z | LongPaths (o z) (r z)} := by
  simp only [LongPaths, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun l =>
    (measurableSet_validPath o r ho hr l).inter (MeasurableSet.const _)

def extendable (o : ℕ) (r : ℕ → ℕ → Prop) (l : List ℕ) : Prop :=
  ∀ n, ∃ q : List ℕ, ValidPath o r (l ++ q) ∧ n ≤ q.length

private theorem measurableSet_extendable (o : Ω → ℕ) (r : Ω → ℕ → ℕ → Prop) (ho : Measurable o)
    (hr : ∀ a b, MeasurableSet {z | r z a b}) (l : List ℕ) :
    MeasurableSet {z | extendable (o z) (r z) l} := by
  simp only [extendable, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun q =>
    (measurableSet_validPath o r ho hr (l ++ q)).inter (MeasurableSet.const _)

private theorem valid_prefix {o : ℕ} {r : ℕ → ℕ → Prop} {l q : List ℕ}
    (h : ValidPath o r (l ++ q)) : ValidPath o r l := by
  refine ⟨?_, h.2.1.of_append_left, h.2.2.left_of_append⟩
  cases l with
  | nil => simp
  | cons a l => exact h.1

private theorem next_finite (o : ℕ) (r : ℕ → ℕ → Prop) (hf : ∀ a, {b | b ≠ a ∧ r a b}.Finite)
    (l : List ℕ) : {a | ValidPath o r (l ++ [a])}.Finite := by
  cases l using List.reverseRecOn with
  | nil =>
    apply (Set.finite_singleton o).subset
    intro a ha
    exact ha.1 a (by simp)
  | append_singleton l b =>
    apply (hf b).subset
    intro a ha
    have hne : a ≠ b := by
      intro he
      subst a
      have hdup : (l ++ [b,b]).Nodup := by simpa [List.append_assoc] using ha.2.1
      simpa using hdup.of_append_right
    exact ⟨hne, (List.isChain_append.mp ha.2.2).2.2 b (by simp) a (by simp)⟩

private theorem extendable_step {o : ℕ} {r : ℕ → ℕ → Prop} (hf : ∀ a, {b | b ≠ a ∧ r a b}.Finite)
    {l : List ℕ} (h : extendable o r l) : ∃ a, extendable o r (l ++ [a]) := by
  by_contra! hn
  simp only [extendable, not_forall, not_exists, not_and, not_le] at hn
  choose bound hb using hn
  let F := (next_finite o r hf l).toFinset
  obtain ⟨q,hq,hqL⟩ := h (F.sup bound + 1)
  cases q with
  | nil => simp at hqL
  | cons a q =>
    have hpath : ValidPath o r ((l ++ [a]) ++ q) := by simpa only [List.append_assoc,List.singleton_append] using hq
    have ha : a ∈ F := (next_finite o r hf l).mem_toFinset.mpr (valid_prefix hpath)
    have hsmall := hb a q hpath
    have hbound := Finset.le_sup (f := bound) ha
    simp only [List.length_cons] at hqL
    omega

def pathPrefix (o : ℕ) (r : ℕ → ℕ → Prop) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let l := pathPrefix o r n
    l ++ [firstNat (fun a => extendable o r (l ++ [a]))]

def pathVertex (o : ℕ) (r : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  firstNat (fun a => extendable o r (pathPrefix o r n ++ [a]))

theorem measurable_pathVertex (o : Ω → ℕ) (r : Ω → ℕ → ℕ → Prop) (ho : Measurable o)
    (hr : ∀ a b, MeasurableSet {z | r z a b}) (n : ℕ) :
    Measurable (fun z => pathVertex (o z) (r z) n) := by
  let next (z : Ω) (l : List ℕ) := firstNat (fun a => extendable (o z) (r z) (l ++ [a]))
  have hm : Measurable (fun p : Ω × List ℕ => next p.1 p.2) := by
    apply measurable_from_prod_countable_left
    intro l
    exact measurable_firstNat (fun z a => extendable (o z) (r z) (l ++ [a]))
      (fun a => measurableSet_extendable o r ho hr (l ++ [a]))
  have hp (k : ℕ) : Measurable (fun z => pathPrefix (o z) (r z) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (measurable_of_countable (fun q : List ℕ × ℕ => q.1 ++ [q.2])).comp
        (ih.prodMk (hm.comp (measurable_id.prodMk ih)))
  exact hm.comp (measurable_id.prodMk (hp n))

theorem pathVertex_valid {o : ℕ} {r : ℕ → ℕ → Prop} (hlong : LongPaths o r)
    (hf : ∀ a, {b | b ≠ a ∧ r a b}.Finite) (n : ℕ) :
    ValidPath o r ((List.range n).map (pathVertex o r)) := by
  have h (k : ℕ) : extendable o r (pathPrefix o r k) := by
    induction k with
    | zero => simpa [pathPrefix, extendable, LongPaths] using hlong
    | succ k ih => exact firstNat_spec _ (extendable_step hf ih)
  have he (k : ℕ) : (List.range k).map (pathVertex o r) = pathPrefix o r k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, ih]; rfl
  obtain ⟨q, hq, _⟩ := h n 0
  exact he n ▸ valid_prefix hq

theorem pathVertex_spec {o : ℕ} {r : ℕ → ℕ → Prop} (hlong : LongPaths o r)
    (hf : ∀ a, {b | b ≠ a ∧ r a b}.Finite) :
    pathVertex o r 0 = o ∧ Function.Injective (pathVertex o r) ∧ ∀ n, r (pathVertex o r n) (pathVertex o r (n+1)) := by
  have h := pathVertex_valid hlong hf
  refine ⟨(h 1).1 _ (by simp), ?_, ?_⟩
  · intro i j he
    let k := max i j + 1
    have hi : i ∈ List.range k := List.mem_range.mpr (by dsimp [k]; omega)
    have hj : j ∈ List.range k := List.mem_range.mpr (by dsimp [k]; omega)
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp (h k).2.1 i hi j hj he
  · intro n
    have hh := (List.isChain_iff_getElem.mp (h (n+2)).2.2) n (by simp)
    simpa using hh

end BRW.Recurrence
