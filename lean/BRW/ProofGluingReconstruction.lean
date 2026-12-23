module

public import BRW.ProofGluingFibreIdentification
import all BRW.RecurrencePlaneAssembly
import all BRW.ProofLocalReadingDensity
import all BRW.ProofGluingFibreIdentification
import all BRW.RecurrenceNamedTreeBalance

@[expose] public section

/-! Reconstruction of a finite named side and its continuation in §5.2. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical

namespace BRW.Recurrence.NamedCut
open Colonies

variable {d : ℕ} [NeZero d] {p : CriticalOffspring} {C : NamedCut}
  {F : Finset ℕ} {e f : ℕ}

private theorem encode_append_lt {u v : List ℕ} (w : List ℕ)
    (h : Encodable.encode u < Encodable.encode v) :
    Encodable.encode (w ++ u) < Encodable.encode (w ++ v) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    exact Nat.succ_lt_succ (Nat.pair_lt_pair_right (Encodable.encode a) ih)

private theorem encode_proper_prefix (u : List ℕ) {w : List ℕ} (hw : w ≠ []) :
    Encodable.encode u < Encodable.encode (u ++ w) := by
  have h : Encodable.encode ([] : List ℕ) < Encodable.encode w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons a w => simp
  simpa only [List.append_nil] using encode_append_lt u h

/-- The least-address rule for naming a continuation colony is preserved
when the continuation is attached at a different prefix. -/
theorem continuationAddress_le_iff (cut cut' u v : List ℕ) :
    Encodable.encode (cut ++ u) ≤ Encodable.encode (cut ++ v) ↔
      Encodable.encode (cut' ++ u) ≤ Encodable.encode (cut' ++ v) := by
  rcases lt_trichotomy (Encodable.encode u) (Encodable.encode v) with h | h | h
  · exact iff_of_true (encode_append_lt cut h).le (encode_append_lt cut' h).le
  · simp [Encodable.encode_injective h]
  · exact iff_of_false (encode_append_lt cut h).not_ge (encode_append_lt cut' h).not_ge

private theorem pair_lt_iff {a b c d : ℕ} :
    Nat.pair a b < Nat.pair c d ↔
      max a b < max c d ∨
      (max a b = max c d ∧ (a < c ∨ (a = c ∧ b < d))) := by
  rcases lt_trichotomy (max a b) (max c d) with h | h | h
  · have hp := (Nat.pair_lt_max_add_one_sq a b).trans_le
      (le_trans (Nat.pow_le_pow_left h 2)
        ((Nat.le_add_right _ _).trans (Nat.max_sq_add_min_le_pair c d)))
    exact iff_of_true hp (Or.inl h)
  · simp only [h, lt_self_iff_false, false_or, true_and]
    by_cases hab : a < b <;> by_cases hcd : c < d
    · rw [max_eq_right hab.le, max_eq_right hcd.le] at h
      subst d
      simp only [Nat.pair, ite_eq_left hab, ite_eq_left hcd, Nat.add_lt_add_iff_left,
        lt_self_iff_false, and_false, or_false]
    · rw [max_eq_right hab.le, max_eq_left (Nat.le_of_not_gt hcd)] at h
      subst c
      rw [Nat.pair, ite_eq_left hab, Nat.pair, ite_eq_right hcd]
      omega
    · rw [max_eq_left (Nat.le_of_not_gt hab), max_eq_right hcd.le] at h
      subst d
      rw [Nat.pair, ite_eq_right hab, Nat.pair, ite_eq_left hcd]
      omega
    · rw [max_eq_left (Nat.le_of_not_gt hab), max_eq_left (Nat.le_of_not_gt hcd)] at h
      subst c
      simp [Nat.pair, hab, hcd]
  · have hp := (Nat.pair_lt_max_add_one_sq c d).trans_le
      (le_trans (Nat.pow_le_pow_left h 2)
        ((Nat.le_add_right _ _).trans (Nat.max_sq_add_min_le_pair a b)))
    exact iff_of_false hp.asymm (by simp [h.not_gt, h.ne'])

private theorem pair_reindex_lt {g : ℕ → ℕ} (hg : StrictMono g) (a b c d : ℕ) :
    Nat.pair (g a) (g b) < Nat.pair (g c) (g d) ↔ Nat.pair a b < Nat.pair c d := by
  rw [pair_lt_iff, pair_lt_iff]
  simp only [← hg.monotone.map_max, hg.lt_iff_lt, hg.injective.eq_iff]

private def prependCode (cut : List ℕ) (n : ℕ) : ℕ :=
  cut.foldr (fun j m ↦ (Nat.pair j m).succ) n

private theorem prependCode_strictMono (cut : List ℕ) : StrictMono (prependCode cut) := by
  induction cut with
  | nil => exact strictMono_id
  | cons j cut ih =>
    exact fun _ _ h ↦ Nat.succ_lt_succ (Nat.pair_lt_pair_right j (ih h))

private theorem prependCode_encode (cut u : List ℕ) :
    prependCode cut (Encodable.encode u) = Encodable.encode (cut ++ u) := by
  induction cut with
  | nil => rfl
  | cons j cut ih =>
    change (Nat.pair j (prependCode cut _)).succ = _
    rw [ih]
    rfl

/-- The canonical order of incidence keys wholly in the continuation
is unchanged by attaching the same continuation at another address. -/
theorem continuationIncidence_lt_iff (cut cut' u v w x : List ℕ) :
    Encodable.encode (some (cut ++ u, cut ++ v)) <
        Encodable.encode (some (cut ++ w, cut ++ x)) ↔
      Encodable.encode (some (cut' ++ u, cut' ++ v)) <
        Encodable.encode (some (cut' ++ w, cut' ++ x)) := by
  change (Nat.pair (Encodable.encode (cut ++ u)) (Encodable.encode (cut ++ v))).succ <
      (Nat.pair (Encodable.encode (cut ++ w)) (Encodable.encode (cut ++ x))).succ ↔
    (Nat.pair (Encodable.encode (cut' ++ u)) (Encodable.encode (cut' ++ v))).succ <
      (Nat.pair (Encodable.encode (cut' ++ w)) (Encodable.encode (cut' ++ x))).succ
  simp only [Nat.succ_lt_succ_iff, ← prependCode_encode, pair_reindex_lt (prependCode_strictMono _)]

/-- The incoming bond at the cut has the least incidence key on the
continuation side. This accounts for the address pair crossing the cut. -/
theorem continuationEntrance_lt (cut : List ℕ) (hc : cut ≠ []) (u v : List ℕ) :
    Encodable.encode (some (cut, cut.dropLast)) <
      Encodable.encode (some (cut ++ u, cut ++ v)) := by
  have hp : Encodable.encode cut.dropLast < Encodable.encode cut := by
    have h := encode_proper_prefix cut.dropLast (w := [cut.getLast hc]) (by simp)
    rwa [List.dropLast_append_getLast hc] at h
  have ha (w : List ℕ) : Encodable.encode cut ≤ Encodable.encode (cut ++ w) := by
    by_cases hw : w = []
    · simp [hw]
    · exact (encode_proper_prefix cut hw).le
  have hm : StrictMono (fun n ↦ Nat.pair n (Encodable.encode (cut ++ v))) :=
    fun _ _ h ↦ Nat.pair_lt_pair_left _ h
  exact Nat.succ_lt_succ ((Nat.pair_lt_pair_right _ (hp.trans_le (ha v))).trans_le
    (hm.monotone (ha u)))

section Continuation

variable (t t' : PlaneCutPrefix) {z z' : MarkedSample d}

omit [NeZero d] in
private theorem continuation_spine (hz : z.1.1 ∈ t.treeEvent) (n : ℕ) :
    spine z.1.1 (t.exitWord.length + n) =
      t.exitWord ++ spine (t.continuation z).1.1 n := by
  induction n with
  | zero => simpa only [Nat.add_zero, spine, List.append_nil] using hz.1
  | succ n ih =>
    rw [Nat.add_succ, spine, spine, ih, List.append_assoc]
    rfl

omit [NeZero d] in
private theorem continuation_degree (hz : z.1.1 ∈ t.treeEvent) (w : List ℕ) :
    kestenDegree z.1.1 (t.exitWord ++ w) = kestenDegree (t.continuation z).1.1 w := by
  unfold kestenDegree
  rw [List.length_append, continuation_spine t hz]
  simp only [List.append_cancel_left_eq]
  rfl

omit [NeZero d] in
private theorem continuation_mem (hz : z.1.1 ∈ t.treeEvent) (w : List ℕ) :
    t.exitWord ++ w ∈ kestenTree z.1.1 ↔ w ∈ kestenTree (t.continuation z).1.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact iff_of_true (hz.1 ▸ spine_mem_kestenTree _ _) (root_mem_ordinaryTree _)
  | append_singleton w j ih =>
    change t.exitWord ++ (w ++ [j]) ∈ ordinaryTree (kestenDegree z.1.1) ↔
      w ++ [j] ∈ ordinaryTree (kestenDegree (t.continuation z).1.1)
    rw [← List.append_assoc, child_mem_ordinaryTree, child_mem_ordinaryTree, continuation_degree t hz]
    exact and_congr ih Iff.rfl

omit [NeZero d] in
private theorem continuation_step {w : List ℕ} (hw : w ≠ []) :
    (t.continuation z).1.2 w = z.1.2 (t.exitWord ++ w) := by
  change z.1.2 (if w = [] then [] else t.exitWord ++ w) = _
  rw [ite_eq_right hw]

omit [NeZero d] in
private theorem position_with_origin (y : Site d) (δ : StepField d) (w : List ℕ) :
    position y δ w = y + position 0 δ w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih => rw [position_child, position_child, ih, add_assoc]

omit [NeZero d] in
private theorem continuation_position (w : List ℕ) :
    position 0 z.1.2 (t.exitWord ++ w) =
      position (position 0 z.1.2 t.exitWord) (t.continuation z).1.2 w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    rw [← List.append_assoc, position_child, position_child, ih, continuation_step t (by simp),
      List.append_assoc]

omit [NeZero d] in
private theorem exit_parent_mem (hz : z.1.1 ∈ t.treeEvent) :
    t.exitWord.dropLast ∈ kestenTree z.1.1 := by
  apply Descriptive.Tree.mem_of_append (y := [t.exitWord.getLast t.exit_nonempty])
  rw [List.dropLast_append_getLast t.exit_nonempty, ← hz.1]
  exact spine_mem_kestenTree _ _

private theorem exit_parent_step :
    addressAdj t.exitWord t.exitWord.dropLast :=
  Or.inr ⟨t.exitWord.getLast t.exit_nonempty, (List.dropLast_append_getLast t.exit_nonempty).symm⟩

private theorem exit_parent_west_iff :
    position 0 z.1.2 t.exitWord.dropLast = position 0 z.1.2 t.exitWord - unit (0 : Fin d) ↔
      dirVec (z.1.2 t.exitWord) = unit (0 : Fin d) := by
  have hs : position 0 z.1.2 t.exitWord =
      position 0 z.1.2 t.exitWord.dropLast + dirVec (z.1.2 t.exitWord) := by
    have he := List.dropLast_append_getLast t.exit_nonempty
    simpa only [he] using position_child 0 z.1.2 t.exitWord.dropLast (t.exitWord.getLast t.exit_nonempty)
  rw [hs]
  refine ⟨fun h ↦ add_left_cancel (eq_sub_iff_add_eq.mp h).symm, fun h ↦ ?_⟩
  rw [h, add_sub_cancel_right]

private theorem continuation_neighbour {u v : List ℕ} (h : addressAdj (t.exitWord ++ u) v) :
    (∃ w, v = t.exitWord ++ w ∧ addressAdj u w) ∨
      (u = [] ∧ v = t.exitWord.dropLast) := by
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨u ++ [j], hj.trans (List.append_assoc ..), Or.inl ⟨j, rfl⟩⟩
  · cases u using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hj
      exact Or.inr ⟨rfl, by rw [hj, List.dropLast_concat]⟩
    | append_singleton w i =>
      rw [← List.append_assoc] at hj
      exact Or.inl ⟨w, (List.append_singleton_inj.mp hj).1.symm, Or.inr ⟨i, rfl⟩⟩

private theorem shifted_neighbour {u v : List ℕ} (h : addressAdj u v) :
    addressAdj (t.exitWord ++ u) (t.exitWord ++ v) := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, (List.append_assoc ..).symm⟩
  · exact Or.inr ⟨j, (List.append_assoc ..).symm⟩

private theorem continuation_neighbour_test (hz : z.1.1 ∈ t.treeEvent)
    (hz' : z'.1.1 ∈ t'.treeEvent) (hc : t.continuation z = t'.continuation z')
    (hstep : z.1.2 t.exitWord = z'.1.2 t'.exitWord) (u : List ℕ)
    (h : ∀ v, v ∈ kestenTree z.1.1 → addressAdj (t.exitWord ++ u) v →
      position 0 z.1.2 v = position 0 z.1.2 (t.exitWord ++ u) - unit (0 : Fin d)) :
    ∀ v, v ∈ kestenTree z'.1.1 → addressAdj (t'.exitWord ++ u) v →
      position 0 z'.1.2 v = position 0 z'.1.2 (t'.exitWord ++ u) - unit (0 : Fin d) := by
  intro v hv ha
  rcases continuation_neighbour t' ha with ⟨w, rfl, hw⟩ | ⟨rfl, rfl⟩
  · have hm : t.exitWord ++ w ∈ kestenTree z.1.1 :=
      (continuation_mem t hz w).mpr (hc.symm ▸ (continuation_mem t' hz' w).mp hv)
    have hp := h (t.exitWord ++ w) hm (shifted_neighbour t hw)
    rw [continuation_position, continuation_position] at hp ⊢
    rw [position_with_origin _ _ w, position_with_origin _ _ u, add_sub_assoc] at hp ⊢
    exact congrArg (position 0 z'.1.2 t'.exitWord + ·)
      (by simpa only [hc] using add_left_cancel hp)
  · simp only [List.append_nil] at h ⊢
    have hp := (exit_parent_west_iff t).mp
      (h _ (exit_parent_mem t hz) (exit_parent_step t))
    exact (exit_parent_west_iff t').mpr (hstep ▸ hp)

/-- The continuing particles, including the marked far endpoint, have the
same bud status after a splice with the same outgoing direction (line 1785). -/
theorem continuation_rawBud_iff (p : CriticalOffspring)
    (hz : z.1.1 ∈ t.treeEvent) (hz' : z'.1.1 ∈ t'.treeEvent)
    (hc : t.continuation z = t'.continuation z')
    (hstep : z.1.2 t.exitWord = z'.1.2 t'.exitWord) (u : List ℕ) :
    rawBud p z (t.exitWord ++ u) ↔ rawBud p z' (t'.exitWord ++ u) := by
  have hcoin : (marking p z).heads (t.exitWord ++ u) = (marking p z').heads (t'.exitWord ++ u) :=
    congrArg (fun x : MarkedSample d ↦ x.2.1 u) hc
  have hdeg := (continuation_degree t hz u).trans
    ((congrArg (fun x : MarkedSample d ↦ kestenDegree x.1.1 u) hc).trans
      (continuation_degree t' hz' u).symm)
  have hn : t.exitWord ++ u ≠ [] := by simp [t.exit_nonempty]
  have hn' : t'.exitWord ++ u ≠ [] := by simp [t'.exit_nonempty]
  refine ⟨fun h ↦ ⟨hn', hcoin ▸ h.2.1, hdeg ▸ h.2.2.1, ?_⟩,
    fun h ↦ ⟨hn, hcoin.symm ▸ h.2.1, hdeg.symm ▸ h.2.2.1, ?_⟩⟩
  · exact continuation_neighbour_test t t' hz hz' hc hstep u h.2.2.2
  · exact continuation_neighbour_test t' t hz' hz hc.symm hstep.symm u h.2.2.2

private abbrev contractedAddressStep (p : CriticalOffspring) (z : MarkedSample d)
    (u v : List ℕ) : Prop :=
  u ∈ kestenTree z.1.1 ∧ v ∈ kestenTree z.1.1 ∧ addressAdj u v ∧
    (rawBud p z u ∨ rawBud p z v)

private theorem continuation_reachable (p : CriticalOffspring)
    (hNear : ¬rawBud p z t.exitWord.dropLast) (hFar : ¬rawBud p z t.exitWord) (u v : List ℕ) :
    Relation.ReflTransGen (contractedAddressStep p z) (t.exitWord ++ u) (t.exitWord ++ v) ↔
    Relation.ReflTransGen (fun a b ↦ contractedAddressStep p z (t.exitWord ++ a) (t.exitWord ++ b)) u v := by
  let R := fun a b ↦ contractedAddressStep p z (t.exitWord ++ a) (t.exitWord ++ b)
  have stay {w} (h : Relation.ReflTransGen (contractedAddressStep p z) (t.exitWord ++ u) w) :
      ∃ j, w = t.exitWord ++ j ∧ Relation.ReflTransGen R u j := by
    induction h with
    | refl => exact ⟨u, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨w, rfl, hw⟩ := ih
      rcases continuation_neighbour t h.2.2.1 with ⟨j, rfl, _⟩ | ⟨rfl, rfl⟩
      · exact ⟨j, rfl, hw.tail h⟩
      · have hb := h.2.2.2
        rw [List.append_nil] at hb
        exact hb.elim (fun hh ↦ (hFar hh).elim) (fun hh ↦ (hNear hh).elim)
  constructor
  · intro h
    obtain ⟨j, he, hj⟩ := stay h
    obtain rfl : v = j := List.append_cancel_left he
    exact hj
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h

private theorem shifted_neighbour_iff (u v : List ℕ) :
    addressAdj (t.exitWord ++ u) (t.exitWord ++ v) ↔ addressAdj u v := by
  refine ⟨?_, shifted_neighbour t⟩
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  · exact Or.inl ⟨j, List.append_cancel_left (hj.trans (List.append_assoc ..))⟩
  · exact Or.inr ⟨j, List.append_cancel_left (hj.trans (List.append_assoc ..))⟩

/-- When the two ends of the seam are cores, the same continuation
induces exactly the same colony equivalence on its particles. -/
theorem continuation_sameClass_iff (p : CriticalOffspring)
    (hz : z.1.1 ∈ t.treeEvent) (hz' : z'.1.1 ∈ t'.treeEvent)
    (hc : t.continuation z = t'.continuation z')
    (hstep : z.1.2 t.exitWord = z'.1.2 t'.exitWord)
    (hNear : ¬rawBud p z t.exitWord.dropLast) (hFar : ¬rawBud p z t.exitWord)
    (hNear' : ¬rawBud p z' t'.exitWord.dropLast) (hFar' : ¬rawBud p z' t'.exitWord)
    (u v : List ℕ) :
    sameClass p z (t.exitWord ++ u) (t.exitWord ++ v) ↔
      sameClass p z' (t'.exitWord ++ u) (t'.exitWord ++ v) := by
  have hmem (a : List ℕ) : t.exitWord ++ a ∈ kestenTree z.1.1 ↔
      t'.exitWord ++ a ∈ kestenTree z'.1.1 := by
    rw [continuation_mem t hz, continuation_mem t' hz', hc]
  have hrel (a b : List ℕ) :
      contractedAddressStep p z (t.exitWord ++ a) (t.exitWord ++ b) ↔
        contractedAddressStep p z' (t'.exitWord ++ a) (t'.exitWord ++ b) :=
    and_congr (hmem a) (and_congr (hmem b) (and_congr
      ((shifted_neighbour_iff t a b).trans (shifted_neighbour_iff t' a b).symm)
      (or_congr (continuation_rawBud_iff t t' p hz hz' hc hstep a)
        (continuation_rawBud_iff t t' p hz hz' hc hstep b))))
  rw [sameClass_iff_reachable, sameClass_iff_reachable]
  change (_ ∧ Relation.ReflTransGen (contractedAddressStep p z) (t.exitWord ++ u) (t.exitWord ++ v)) ↔
    (_ ∧ Relation.ReflTransGen (contractedAddressStep p z') (t'.exitWord ++ u) (t'.exitWord ++ v))
  rw [continuation_reachable t p hNear hFar, continuation_reachable t' p hNear' hFar']
  exact and_congr (hmem u) ⟨Relation.ReflTransGen.mono (fun a b ↦ (hrel a b).mp) u v,
    Relation.ReflTransGen.mono (fun a b ↦ (hrel a b).mpr) u v⟩

end Continuation

omit [NeZero d] in
private theorem directionVector_injective : Function.Injective (@dirVec d) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> first | rfl | simp [dirVec] at he
  · exact False.elim (by cases b <;> cases c <;> simp [dirVec, hij] at he)

-- Reuse the address equations of the forward assembly.
local macro "assemblyPrivate%" n:ident : term => do
  let decl := `BRW.Recurrence.ColonyRoutes ++ n.getId
  let hidden := Lean.mkPrivateNameCore `BRW.RecurrencePlaneAssembly decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "readingPrivate%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId
  let hidden := Lean.mkPrivateNameCore `BRW.ProofLocalReadingDensity decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

private theorem assemblyEntry_nil (cfg : List ℕ → PlaneColonyCode) :
    (assemblyPrivate% entry) cfg [] = [] := by
  change List.reverseRecOn (motive := fun _ ↦ List ℕ) [] []
    (fun p i w ↦ w ++ (assemblyPrivate% block) cfg p i) = []
  rw [List.reverseRecOn_nil]

section Assembled

variable {k : ℕ} (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d) (cfg : List ℕ → PlaneColonyCode)
  (valid : ∀ v ∈ S.vertices, (cfg v).Valid k (S.inventory v) (dir v) (S.entrance v))

private abbrev assembledRow (x : S.LocalParticle cfg) : (S.decorated dir cfg valid).tree.parents :=
  S.allocation dir cfg valid x

private theorem assembledChild {x : S.LocalParticle cfg} {j : ℕ}
    (hj : j < ((cfg x.1.val).2 x.2).2.length) :
    S.address cfg x ++ [j] ∈ (S.decorated dir cfg valid).tree.parents ∨
      S.address cfg x ++ [j] = (S.decorated dir cfg valid).tree.exitWord := by
  have hp : S.address cfg x ∈ S.parents cfg := (assembledRow S dir cfg valid x).property
  exact (assemblyPrivate% child) S dir cfg valid hp j
    ((S.degree_address dir cfg valid x).symm ▸ hj)

private theorem assembledChildStep {x : S.LocalParticle cfg} {j : ℕ}
    (h : S.address cfg x ++ [j] ∈ (S.decorated dir cfg valid).tree.steps) :
    (S.decorated dir cfg valid).dir ⟨_, h⟩ =
      match ((cfg x.1.val).2 x.2).2[j]? with
      | some (some i) => dir x.1.val i
      | _ => (0, decide (Even x.2.val.length)) := by
  let w := S.address cfg x ++ [j]
  let step (y : S.LocalParticle cfg) (i : ℕ) : Dir d :=
    match ((cfg y.1.val).2 y.2).2[i]? with
    | some (some a) => dir y.1.val a
    | _ => (0, decide (Even y.2.val.length))
  change (if hn : w ≠ [] then
    if hp : w.dropLast ∈ S.parents cfg then
      step ((S.allocation dir cfg valid).symm ⟨_, hp⟩) (w.getLast hn)
    else (0, true) else (0, true)) = step x j
  have hn : S.address cfg x ++ [j] ≠ [] := by simp
  have hp : S.address cfg x ∈ S.parents cfg := (assembledRow S dir cfg valid x).property
  simp only [w, dite_eq_left hn, List.dropLast_concat, dite_eq_left hp, List.getLast_concat]
  change step ((S.allocation dir cfg valid).symm ((S.allocation dir cfg valid) x)) j = _
  rw [Equiv.symm_apply_apply]

private theorem assembled_step_of_child {x : S.LocalParticle cfg} {j : ℕ}
    (hj : j < ((cfg x.1.val).2 x.2).2.length) :
    S.address cfg x ++ [j] ∈ (S.decorated dir cfg valid).tree.steps := by
  rcases assembledChild S dir cfg valid hj with h | h
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, h⟩)
  · exact Finset.mem_insert.mpr (Or.inl h)

private theorem assembledExit_slot :
    let c := S.decorated dir cfg valid
    ∃ edge : (cfg S.out_parent).Slot,
      (cfg S.out_parent).slotLabel edge = some S.out_label ∧
      c.tree.exitWord = S.address cfg ⟨⟨S.out_parent, S.out_mem⟩, edge.1⟩ ++ [edge.2.val] := by
  let c := S.decorated dir cfg valid
  obtain ⟨edge, he, _⟩ := (valid S.out_parent S.out_mem).distinct_exits S.out_label
    ((S.children S.out_parent S.out_mem S.out_label).mpr (Or.inr S.terminal_eq.symm))
  refine ⟨edge, he, ?_⟩
  change (assemblyPrivate% entry) cfg S.terminal =
    ((assemblyPrivate% entry) cfg S.out_parent ++ edge.1.val) ++ [edge.2.val]
  rw [S.terminal_eq, assemblyPrivate% entry_child,
    (assemblyPrivate% block_at) S dir cfg valid S.out_mem edge he, List.append_assoc]

private theorem assembledExit_direction :
    let c := S.decorated dir cfg valid
    c.dir ⟨c.tree.exitWord, Finset.mem_insert_self _ _⟩ = dir S.out_parent S.out_label := by
  let c := S.decorated dir cfg valid
  obtain ⟨edge, he, hw⟩ := assembledExit_slot S dir cfg valid
  let x : S.LocalParticle cfg := ⟨⟨S.out_parent, S.out_mem⟩, edge.1⟩
  have hs := assembled_step_of_child S dir cfg valid (x := x) edge.2.isLt
  have hdir := assembledChildStep S dir cfg valid hs
  have hget : ((cfg S.out_parent).2 edge.1).2[edge.2.val]? = some (some S.out_label) :=
    (List.getElem?_eq_getElem edge.2.isLt).trans (congrArg some he)
  have heq : (⟨c.tree.exitWord, Finset.mem_insert_self _ _⟩ : c.tree.steps) =
      ⟨S.address cfg x ++ [edge.2.val], hs⟩ := Subtype.ext hw
  dsimp only
  rw [heq, hdir]
  change (match ((cfg S.out_parent).2 edge.1).2[edge.2.val]? with
    | some (some i) => dir S.out_parent i
    | _ => (0, decide (Even edge.1.val.length))) = _
  rw [hget]

private theorem assembledRoot_core (tag : S.vertices ≃ C.inside) (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    (v : S.vertices) :
    let r := S.namedReading dir cfg valid
    let R : Reading C d := ⟨r.1, fun u ↦ tag (r.2 u)⟩
    IsReadingCore p R (tag v)
      (assembledRow S dir cfg valid ⟨v, ⟨[], (valid _ v.property).root_mem⟩⟩) := by
  let u : (cfg v.val).1 := ⟨[], (valid _ v.property).root_mem⟩
  let x : S.LocalParticle cfg := ⟨v, u⟩
  let c := S.decorated dir cfg valid
  let addr := assembledRow S dir cfg valid x
  let δ : StepField d := (readingPrivate% prefixDirections) c
  refine ⟨?_, ?_⟩
  · exact congrArg (fun a : S.LocalParticle cfg ↦ tag a.1)
      ((S.allocation dir cfg valid).symm_apply_apply x)
  · change ¬(readingPrivate% prefixBud) p c addr
    intro hb
    change addr.val ≠ [] ∧ c.coin addr = true ∧ c.tree.degree addr.val =
      (exists_bud_offspring_count p).choose ∧
      ∀ w, (w ∈ c.tree.parents ∨ w = c.tree.exitWord) → addressAdj addr.val w →
        position 0 δ w = position 0 δ addr.val - unit (0 : Fin d) at hb
    have hw : v.val ≠ [] := by
      intro hv
      apply hb.1
      change (assemblyPrivate% entry) cfg v.val ++ [] = []
      rw [hv, assemblyEntry_nil, List.append_nil]
    let prev := v.val.dropLast
    let label := v.val.getLast hw
    have hv : prev ++ [label] = v.val := List.dropLast_append_getLast hw
    have hprev : prev ∈ S.vertices := S.parent prev label (hv ▸ v.property)
    obtain ⟨edge, hedge, _⟩ := (valid prev hprev).distinct_exits label
      ((S.children prev hprev label).mpr (Or.inl (hv ▸ v.property)))
    let y : S.LocalParticle cfg := ⟨⟨prev, hprev⟩, edge.1⟩
    have heq : addr.val = S.address cfg y ++ [edge.2.val] := by
      change (assemblyPrivate% entry) cfg v.val ++ [] =
        ((assemblyPrivate% entry) cfg prev ++ edge.1.val) ++ [edge.2.val]
      rw [List.append_nil, ← hv, assemblyPrivate% entry_child,
        (assemblyPrivate% block_at) S dir cfg valid hprev edge hedge, List.append_assoc]
    have ystep := assembled_step_of_child S dir cfg valid (x := y) edge.2.isLt
    have hyδ : δ (S.address cfg y ++ [edge.2.val]) = dir prev label := by
      have hget : ((cfg prev).2 edge.1).2[edge.2.val]? = some (some label) :=
        (List.getElem?_eq_getElem edge.2.isLt).trans (congrArg some hedge)
      rw [show δ _ = c.dir ⟨_, ystep⟩ from dite_eq_left ystep,
        assembledChildStep S dir cfg valid]
      change (match ((cfg prev).2 edge.1).2[edge.2.val]? with
        | some (some i) => dir prev i
        | _ => (0, decide (Even edge.1.val.length))) = _
      rw [hget]
    have hpos := hb.2.2.2 (S.address cfg y)
      (Or.inl (assembledRow S dir cfg valid y).property) (Or.inr ⟨_, heq⟩)
    rw [heq, position_child, hyδ] at hpos
    have heast : dir prev label = (0, true) := by
      apply directionVector_injective
      rw [dirVec_eq_unit]
      have h := (eq_sub_iff_add_eq.mp hpos).symm
      exact add_left_cancel h
    have hwest : dir v.val (S.entrance v.val) = (0, false) := by
      have h := hEntrance prev label (hv ▸ v.property)
      simpa only [hv, heast, Bool.not_true] using h
    have hcoin : ((cfg v.val).2 u).1 = true :=
      ((congrArg (fun z : S.LocalParticle cfg ↦ ((cfg z.1.val).2 z.2).1)
        ((S.allocation dir cfg valid).symm_apply_apply x)).symm.trans hb.2.1)
    have hdeg : ((cfg v.val).2 u).2.length = k :=
      (S.degree_address dir cfg valid x).symm.trans (hb.2.2.1.trans hk.symm)
    -- At the local root all child directions would have to point west.
    -- Its internal slots point east, and the external slots appear in the code.
    have hchildren : ∀ t ∈ ((cfg v.val).2 u).2, ∃ i, t = some i ∧ dir v.val i = (0, false) := by
      intro t ht
      obtain ⟨j, hj⟩ := List.get_of_mem ht
      have hs := assembled_step_of_child S dir cfg valid (x := x) j.isLt
      have hp := hb.2.2.2 _ (assembledChild S dir cfg valid (x := x) j.isLt) (Or.inl ⟨j.val, rfl⟩)
      change position 0 δ (S.address cfg x ++ [j.val]) =
        position 0 δ (S.address cfg x) - unit (0 : Fin d) at hp
      rw [position_child] at hp
      have hd : δ (S.address cfg x ++ [j.val]) = (0, false) := by
        apply directionVector_injective
        rw [dirVec_eq_neg_unit]
        exact add_left_cancel (by simpa only [sub_eq_add_neg] using hp)
      rw [show δ _ = c.dir ⟨_, hs⟩ from dite_eq_left hs,
        assembledChildStep S dir cfg valid] at hd
      have hget : ((cfg v.val).2 u).2[j.val]? = some t :=
        (List.getElem?_eq_getElem j.isLt).trans (congrArg some hj)
      change (match ((cfg v.val).2 u).2[j.val]? with
        | some (some i) => dir v.val i
        | _ => (0, true)) = _ at hd
      rw [hget] at hd
      cases t with
      | none => simp at hd
      | some i => exact ⟨i, rfl, hd⟩
    exact (valid v.val v.property).entrance_core u rfl ⟨hcoin, hdeg, hwest, hchildren⟩

private theorem assembledNear_core (tag : S.vertices ≃ C.inside)
    (hk : k = (exists_bud_offspring_count p).choose)
    (hEntrance : ∀ v j, v ++ [j] ∈ S.vertices →
      dir (v ++ [j]) (S.entrance (v ++ [j])) = ((dir v j).1, !(dir v j).2))
    {z : MarkedSample d} (hz : z ∈ (S.decorated dir cfg valid).event) :
    ¬rawBud p z (S.decorated dir cfg valid).tree.exitWord.dropLast := by
  let c := S.decorated dir cfg valid
  let v : S.vertices := ⟨S.out_parent, S.out_mem⟩
  obtain ⟨edge, he, hw⟩ := assembledExit_slot S dir cfg valid
  let x : S.LocalParticle cfg := ⟨v, edge.1⟩
  change ¬rawBud p z c.tree.exitWord.dropLast
  rw [hw, List.dropLast_concat]
  by_cases hn : edge.1.val = []
  · obtain ⟨u, j⟩ := edge
    change u.val = [] at hn
    have hu : u = ⟨[], (valid _ v.property).root_mem⟩ := Subtype.ext hn
    subst u
    have hcore := (assembledRoot_core S dir cfg valid tag hk hEntrance v).2
    exact fun hb ↦ hcore (((readingPrivate% prefixBud_iff) p hz _).mpr hb)
  · let j := edge.1.val.getLast hn
    let u : (cfg S.out_parent).1 := ⟨edge.1.val.dropLast, (valid _ S.out_mem).parent_mem edge.1 hn⟩
    let y : S.LocalParticle cfg := ⟨v, u⟩
    have hlocal : u.val ++ [j] = edge.1.val := List.dropLast_append_getLast hn
    have hadr : S.address cfg y ++ [j] = S.address cfg x := by
      change ((assemblyPrivate% entry) cfg v.val ++ u.val) ++ [j] =
        (assemblyPrivate% entry) cfg v.val ++ edge.1.val
      rw [List.append_assoc, hlocal]
    have hparent : ¬Even u.val.length := by
      intro hEven
      have hOdd : Odd edge.1.val.length := by
        rw [← hlocal, List.length_append, List.length_singleton, Nat.odd_add_one]
        exact Nat.not_odd_iff_even.mpr hEven
      have hnone := ((valid _ S.out_mem).bud_test edge.1 hOdd).2.2 _
        (List.get_mem ((cfg S.out_parent).2 edge.1).2 edge.2)
      exact Option.some_ne_none _ (he.symm.trans hnone)
    have hget := ((valid _ S.out_mem).internal_children u j).mp (hlocal.symm ▸ edge.1.property)
    have hlt : j < ((cfg S.out_parent).2 u).2.length :=
      (List.getElem?_eq_some_iff.mp hget).choose
    have hs := assembled_step_of_child S dir cfg valid (x := y) hlt
    have hd := assembledChildStep S dir cfg valid hs
    change c.dir ⟨_, hs⟩ =
      (match ((cfg S.out_parent).2 u).2[j]? with
       | some (some i) => dir S.out_parent i
       | _ => (0, decide (Even u.val.length))) at hd
    rw [hget, decide_eq_false hparent] at hd
    have hdir := (((c.mem_event z).mp hz).2.1 ⟨_, hs⟩).trans hd
    have hmem := ((c.tree.rootSide_exact ((c.mem_event z).mp hz).1 _).mp
      (assembledRow S dir cfg valid y).property).1
    intro hb
    have hadj : addressAdj (S.address cfg x) (S.address cfg y) := Or.inr ⟨j, hadr.symm⟩
    have hpos := hb.2.2.2 _ hmem hadj
    rw [← hadr, position_child, hdir, dirVec_eq_neg_unit] at hpos
    have hvec : -unit (0 : Fin d) = unit (0 : Fin d) :=
      add_left_cancel (eq_sub_iff_add_eq.mp hpos).symm
    have h0 := congrFun hvec (0 : Fin d)
    simp [unit] at h0

end Assembled

def readingRoot (r : Reading C d) : C.inside :=
  r.2 ⟨[], (r.1.tree.rootSide []).mpr ⟨root_mem_ordinaryTree _, by
    simpa using r.1.tree.exit_nonempty⟩⟩

private theorem namedReading_root {k : ℕ} (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d)
    (cfg : List ℕ → PlaneColonyCode)
    (valid : ∀ v ∈ S.vertices, (cfg v).Valid k (S.inventory v) (dir v) (S.entrance v))
    (tag : S.vertices ≃ C.inside) :
    let r := S.namedReading dir cfg valid
    readingRoot (⟨r.1, fun u ↦ tag (r.2 u)⟩ : Reading C d) = tag ⟨[], S.root⟩ := by
  let x : S.LocalParticle cfg := ⟨⟨[], S.root⟩, ⟨[], (valid [] S.root).root_mem⟩⟩
  have hx : ((S.allocation dir cfg valid) x).val = [] := by
    change (assemblyPrivate% entry) cfg [] ++ [] = []
    rw [assemblyEntry_nil, List.append_nil]
  let row : S.parents cfg := ⟨[], hx ▸ ((S.allocation dir cfg valid) x).property⟩
  have he : (S.allocation dir cfg valid).symm row = x :=
    (S.allocation dir cfg valid).symm_apply_eq.mpr (Subtype.ext hx.symm)
  exact congrArg (fun a : S.LocalParticle cfg ↦ tag a.1) he

private theorem assemble_root {k : ℕ} (S : ColonyRoutes) (dir : List ℕ → ℕ → Dir d)
    (tag : S.vertices ≃ C.inside) (a : S.Choices (k := k) dir) :
    readingRoot (S.assemble dir tag a) = tag ⟨[], S.root⟩ := by
  unfold ColonyRoutes.assemble
  apply namedReading_root

abbrev readingInventory (r : Reading C d) (a : C.inside) : Finset ℕ :=
  slotInventory C (readingTree C r) (readingRoot r) a

abbrev InCompletion {i : GluingIndex C} (D : SlotGluingData d C F e f i)
    (b : Bool) (r : Reading C d) : Prop :=
  r ∈ (⟨D.direction, D.completion, Set.univ, MeasurableSet.univ⟩ :
    GluingDatum p d C i).support b

private theorem inCompletion_root {i : GluingIndex C} (D : SlotGluingData d C F e f i)
    {b : Bool} {r : Reading C d} (hr : InCompletion (p := p) D b r) : readingRoot r = i.1 := by
  let M := D.completion b
  obtain ⟨a, rfl⟩ := hr
  exact (assemble_root M.routes M.dir M.tag a).trans M.root_tag

private theorem inCompletion_tree {i : GluingIndex C} (D : SlotGluingData d C F e f i)
    {b : Bool} {r : Reading C d} (hr : InCompletion (p := p) D b r) :
    readingTree C r = insert (bif b then f else e) F := by
  obtain ⟨a, rfl⟩ := hr
  rw [ColonyRoutes.assemble_tree, SlotGluingData.completion_tree]
  cases b <;> rfl

private theorem inventory_matches {i : GluingIndex C} (D : SlotGluingData d C F e f i)
    {b : Bool} {r : Reading C d} (hr : InCompletion (p := p) D b r)
    (v : (D.completion b).routes.vertices) :
    readingInventory r ((D.completion b).tag v) = (D.completion b).routes.inventory v.val := by
  rw [readingInventory, inCompletion_tree D hr, inCompletion_root D hr]
  rfl

def orderLabels (I : Finset ℕ) (code : ℕ → ℕ) (hinj : Set.InjOn code I) :
    I ≃ (Finset.range I.card) := by
  let key : I ≃ I.image code := Equiv.ofBijective
    (fun j ↦ ⟨code j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩)
    ⟨fun a b h ↦ Subtype.ext (hinj a.property b.property (congrArg Subtype.val h)),
      fun j ↦ by
        obtain ⟨a, ha, h⟩ := Finset.mem_image.mp j.property
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  exact key.trans (((I.image code).orderIsoOfFin (Finset.card_image_of_injOn hinj)).symm.toEquiv.trans
    (rangeToFin I.card).symm)

theorem map_extendLabels (I : Finset ℕ) (E : I ≃ (Finset.range I.card)) :
    I.map E.extendSubtype.toEmbedding = Finset.range I.card := by
  ext j
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    change E.extendSubtype a ∈ Finset.range I.card
    rw [E.extendSubtype_apply_of_mem _ ha]
    exact (E ⟨a, ha⟩).property
  · intro hj
    obtain ⟨a, ha⟩ := E.surjective ⟨j, hj⟩
    exact ⟨a.val, a.property, (E.extendSubtype_apply_of_mem _ a.property).trans
      (congrArg Subtype.val ha)⟩

abbrev IncidenceKey := Option (List ℕ × List ℕ)

/-- An exit to another named slot is keyed by the ordered pair of particle
addresses. The root and marked outgoing bond use their own prescribed keys. -/
def candidateIncidenceKey (r : Reading C d) (a : C.inside) (j : ℕ) : IncidenceKey :=
  if j = 0 then none
  else if j = C.far + 1 then some (r.1.tree.exitWord.dropLast, r.1.tree.exitWord)
  else if h : ∃ (u v : r.1.tree.parents),
      r.2 u = a ∧ (r.2 v).val + 1 = j ∧ addressAdj u.val v.val then
    some (h.choose.val, h.choose_spec.choose.val)
  else none

def canonicalOrder (r : Reading C d) (a : C.inside) :
    readingInventory r a ≃ (Finset.range (readingInventory r a).card) :=
  let code := fun j ↦ Encodable.encode (candidateIncidenceKey r a j)
  if h : Set.InjOn code (readingInventory r a) then orderLabels _ code h
  else orderLabels _ id (Set.injOn_id _)

def readingSeedDecoder (r : Reading C d) (hCore : ∀ a, ∃ u, IsReadingCore p r a u) :
    ReadingSeedView p r where
  hasCore := hCore
  inventory := readingInventory r
  direction := namedIncidenceDirection
  canonical a := (canonicalOrder r a).extendSubtype
  canonical_labels a := map_extendLabels _ (canonicalOrder r a)
  normalize := id
  normalize_law := MeasurePreserving.id _

theorem readingSeedDecoder_matches {i : GluingIndex C} (D : SlotGluingData d C F e f i)
    (hd : D.direction = namedIncidenceDirection) {b : Bool} {r : Reading C d}
    (hr : InCompletion (p := p) D b r) (hCore : ∀ a, ∃ u, IsReadingCore p r a u) :
    (readingSeedDecoder r hCore).Matches (D.completion b) := by
  refine ⟨inCompletion_root D hr, fun v ↦ ⟨inventory_matches D hr v, ?_⟩⟩
  intro j _
  change namedIncidenceDirection ((D.completion b).tag v) j =
    D.direction ((D.completion b).tag v) j
  exact (congrFun (congrFun hd ((D.completion b).tag v)) j).symm

private theorem named_direction_eq (a : C.inside) (b : ℕ) (g : Dir d)
    (h : (PublicData.slot d a.val).1 + dirVec g = (PublicData.slot d b).1) :
    namedIncidenceDirection a (b + 1) = g := by
  unfold namedIncidenceDirection
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  have hex : ∃ g : Dir d, (PublicData.slot d a.val).1 + dirVec g = (PublicData.slot d b).1 := ⟨g, h⟩
  rw [dite_eq_left hex]
  exact directionVector_injective (add_left_cancel (hex.choose_spec.trans h.symm))

private theorem named_direction_reverse (a b : C.inside)
    (h : (lattice d).Adj (PublicData.slot d a.val).1 (PublicData.slot d b.val).1) :
    namedIncidenceDirection (d := d) b (a.val + 1) =
      ((namedIncidenceDirection (d := d) a (b.val + 1)).1,
        !(namedIncidenceDirection (d := d) a (b.val + 1)).2) := by
  obtain ⟨j, h | h⟩ := h
  · have ha : namedIncidenceDirection a (b.val + 1) = (j, true) :=
      named_direction_eq a _ _ (by simpa only [dirVec_eq_unit] using h.symm)
    have hb : namedIncidenceDirection b (a.val + 1) = (j, false) :=
      named_direction_eq b _ _ (by simp [h, dirVec_eq_neg_unit])
    rw [ha, hb]
    rfl
  · have ha : namedIncidenceDirection a (b.val + 1) = (j, false) :=
      named_direction_eq a _ _ (by simp [h, dirVec_eq_neg_unit])
    have hb : namedIncidenceDirection b (a.val + 1) = (j, true) :=
      named_direction_eq b _ _ (by simpa only [dirVec_eq_unit] using h.symm)
    rw [ha, hb]
    rfl

local macro "gluingPrivate%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId
  let hidden := Lean.mkPrivateNameCore `BRW.ProofGluingFibreIdentification decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

local macro "boundaryPrivate%" n:ident : term => do
  let decl := `BRW.Recurrence.NamedCut ++ n.getId
  let hidden := Lean.mkPrivateNameCore `BRW.RecurrenceNamedTreeBalance decl
  return Lean.mkIdent (if ← Lean.Macro.hasDecl decl then decl else hidden)

private theorem completion_entrance_direction {i : GluingIndex C}
    (D : SlotGluingData d C F e f i) (hd : D.direction = namedIncidenceDirection)
    (b : Bool)
    (hgeo : ∀ a b', (slotGraph C (insert (bif b then f else e) F)).Adj a b' →
      (lattice d).Adj (PublicData.slot d a.val).1 (PublicData.slot d b'.val).1) :
    let M := D.completion b
    ∀ v j, v ++ [j] ∈ M.routes.vertices →
      M.dir (v ++ [j]) (M.routes.entrance (v ++ [j])) = ((M.dir v j).1, !(M.dir v j).2) := by
  let M := D.completion b
  dsimp only
  intro v j hj
  let a := M.tag ⟨v, M.routes.parent v j hj⟩
  let a' := M.tag ⟨v ++ [j], hj⟩
  let hT := D.branch_isTree b
  have hv : (gluingPrivate% slotRoute) hT i.1 a = v :=
    (gluingPrivate% route_slotAtRoute) hT i.1 ⟨v, M.routes.parent v j hj⟩
  have hw : (gluingPrivate% slotRoute) hT i.1 a' = v ++ [j] :=
    (gluingPrivate% route_slotAtRoute) hT i.1 ⟨v ++ [j], hj⟩
  have h := (gluingPrivate% slotRoute_child) hT i.1 (v := a) (w := a') (i := j)
  obtain ⟨hn, hp, hl⟩ := h.mp (hw.trans (congrArg (· ++ [j]) hv.symm))
  have ha := hgeo a a' (hp ▸ (gluingPrivate% routeParent_adj) hT i.1 hn)
  change D.direction a' ((gluingPrivate% slotEntrance) hT i.1 a') =
    ((D.direction a j).1, !(D.direction a j).2)
  have hentrance : (gluingPrivate% slotEntrance) hT i.1 a' = a.val + 1 := by
    change (if a' = i.1 then 0 else ((gluingPrivate% routeParent) hT i.1 a').val + 1) = _
    rw [ite_eq_right hn, hp]
  have hlabel : j = a'.val + 1 := hl
  rw [hentrance, hlabel]
  simpa only [← hd] using named_direction_reverse a a' ha

namespace PhysicalGluingSource

variable {W : BudWeights p d} {A B : Finset ℕ} (X : PhysicalGluingSource W A B C F e f)
  (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

/-- A single finite decoder serves all the completions. The same reading
has the same root and incidence inventory at every retained-label index. -/
def decoderOfCores
    (hCore : ∀ (i : sharedGluingIndices C F) b r,
      InCompletion (p := p) (X.diagram he hf hF i) b r → ∀ a, ∃ u, IsReadingCore p r a u) :
    X.Decoder he hf hF where
  view r := if h : ∀ a, ∃ u, IsReadingCore p r a u then some (readingSeedDecoder r h) else none
  supports_view i b r hr := by
    have hc := hCore i b r hr
    exact ⟨readingSeedDecoder r hc, dite_eq_left hc,
      readingSeedDecoder_matches (X.diagram he hf hF i) rfl hr hc⟩

include X he hf in
private theorem branch_latticeAdj (b : Bool) (a a' : C.inside)
    (hab : (slotGraph C (insert (bif b then f else e) F)).Adj a a') :
    (lattice d).Adj (PublicData.slot d a.val).1 (PublicData.slot d a'.val).1 := by
  rcases Finset.mem_insert.mp hab.2 with h | h
  · have hmem : (bif b then f else e) ∈ B := by cases b <;> assumption
    have h := ((boundaryPrivate% crossing_data) W X.viable X.boundary (h.symm ▸ hmem)).2.2.1
    rcases le_total a.val a'.val with hl | hl
    · simpa only [slotBondLabel, min_eq_left hl, max_eq_right hl, Nat.unpair_pair] using h
    · exact (by simpa only [slotBondLabel, min_eq_right hl, max_eq_left hl, Nat.unpair_pair]
        using h : (lattice d).Adj (PublicData.slot d a'.val).1 (PublicData.slot d a.val).1).symm
  · have ht := X.tree.symm.trans (readingTree_eq W X.names X.selected_cut X.reads)
    have hi : (slotGraph C (internal (p := p) C X.sample)).Adj a a' :=
      ht ▸ ⟨hab.1, Finset.mem_insert_of_mem h⟩
    exact (gluingPrivate% bond_sites_adj) X.names ((slotGraph_internal_adj X.sample a a').mp hi)

/-- Each supported completion has a core in every occupied slot. Its local
root passes the core test using the entrance direction of the named bond. -/
theorem supported_hasCore (i : sharedGluingIndices C F) (b : Bool) (r : Reading C d)
    (hr : InCompletion (p := p) (X.diagram he hf hF i) b r) :
    ∀ a, ∃ u, IsReadingCore p r a u := by
  let D := X.diagram he hf hF i
  let M := D.completion b
  have hEntrance := completion_entrance_direction D rfl b (X.branch_latticeAdj he hf b)
  obtain ⟨a, rfl⟩ := hr
  intro v
  obtain ⟨w, rfl⟩ := M.tag.surjective v
  unfold ColonyRoutes.assemble
  exact ⟨_, assembledRoot_core _ _ _ _ M.tag rfl hEntrance w⟩

/-- The decoder and its measurable continuation map are available for
every physical source in the reconstruction statement. -/
def reconstructionDecoder : X.Decoder he hf hF :=
  X.decoderOfCores he hf hF (X.supported_hasCore he hf hF)

/-- The paired completions equipped with the finite decoder. -/
abbrev reconstructionDiagrams : PairedGluingDiagrams p d C F e f :=
  X.diagrams he hf hF (X.reconstructionDecoder he hf hF)

theorem supported_nearEndpoint_core (i : (X.reconstructionDiagrams he hf hF).index)
    (q : (X.reconstructionDiagrams he hf hF).SupportedReading i)
    {z : MarkedSample d} (hz : z ∈ q.val.2.1.event) :
    ¬rawBud p z q.val.2.1.tree.exitWord.dropLast := by
  let D := X.diagram he hf hF i
  let M := D.completion q.val.1
  have hEntrance := completion_entrance_direction D rfl q.val.1 (X.branch_latticeAdj he hf q.val.1)
  obtain ⟨a, ha⟩ := q.property
  have heq : M.routes.assemble M.dir M.tag a = q.val.2 := ha
  rw [← heq] at hz ⊢
  exact assembledNear_core _ _ _ _ M.tag rfl hEntrance hz

private theorem supported_exit_direction (i : sharedGluingIndices C F) (b : Bool)
    {r : Reading C d} (hr : InCompletion (p := p) (X.diagram he hf hF i) b r) :
    r.1.dir ⟨r.1.tree.exitWord, Finset.mem_insert_self _ _⟩ =
      namedIncidenceDirection ⟨C.near, X.selected_cut.1.2.2.2.1⟩ (C.far + 1) := by
  let D := X.diagram he hf hF i
  let M := D.completion b
  have hd : M.dir M.routes.out_parent M.routes.out_label =
      namedIncidenceDirection ⟨C.near, X.selected_cut.1.2.2.2.1⟩ (C.far + 1) := by
    let hT := D.branch_isTree b
    change namedIncidenceDirection
      ((gluingPrivate% slotAtRoute) hT i.val.1
        ((gluingPrivate% slotRoute) hT i.val.1 ⟨C.near, D.near_inside⟩)) (C.far + 1) = _
    exact congrArg (fun a ↦ namedIncidenceDirection a (C.far + 1))
      ((gluingPrivate% slotAtRoute_route) hT i.val.1 ⟨C.near, D.near_inside⟩)
  obtain ⟨a, rfl⟩ := hr
  exact (assembledExit_direction M.routes M.dir _ _).trans hd

theorem exteriorRecord_continuation (i : (X.reconstructionDiagrams he hf hF).index)
    (q : (X.reconstructionDiagrams he hf hF).SupportedReading i) (z : MarkedSample d) :
    ((X.reconstructionDiagrams he hf hF).exteriorRecord i q z).2 =
      q.val.2.1.tree.continuation z := by
  let D := X.reconstructionDiagrams he hf hF
  have hCore := X.supported_hasCore he hf hF i q.val.1 q.val.2 q.property
  have hv : D.view q.val.2 = some (readingSeedDecoder q.val.2 hCore) := dite_eq_left hCore
  have heq := Option.some.inj ((D.view_eq_some i q).symm.trans hv)
  change ((D.supportedView i q).decodedExterior (q.val.2.1.record z)).2 = _
  rw [heq]
  rfl

private theorem supported_samples_exit_direction (i : (X.reconstructionDiagrams he hf hF).index)
    (q q' : (X.reconstructionDiagrams he hf hF).SupportedReading i) {z z' : MarkedSample d}
    (hz : z ∈ q.val.2.1.event) (hz' : z' ∈ q'.val.2.1.event) :
    z.1.2 q.val.2.1.tree.exitWord = z'.1.2 q'.val.2.1.tree.exitWord := by
  have hstep := ((q.val.2.1.mem_event z).mp hz).2.1
    ⟨q.val.2.1.tree.exitWord, Finset.mem_insert_self _ _⟩
  have hstep' := ((q'.val.2.1.mem_event z').mp hz').2.1
    ⟨q'.val.2.1.tree.exitWord, Finset.mem_insert_self _ _⟩
  have hsame := (X.supported_exit_direction he hf hF i q.val.1 q.property).trans
    (X.supported_exit_direction he hf hF i q'.val.1 q'.property).symm
  exact hstep.trans (hsame.trans hstep'.symm)

/-- The condition at the far end of the outgoing edge is a test of the
common continuation and holds for either reading (paper line 1785). -/
theorem farEndpoint_bud_iff (i : (X.reconstructionDiagrams he hf hF).index)
    (q q' : (X.reconstructionDiagrams he hf hF).SupportedReading i) {z z' : MarkedSample d}
    (hz : z ∈ q.val.2.1.event) (hz' : z' ∈ q'.val.2.1.event)
    (hx : (X.reconstructionDiagrams he hf hF).exteriorRecord i q z =
      (X.reconstructionDiagrams he hf hF).exteriorRecord i q' z') :
    rawBud p z q.val.2.1.tree.exitWord ↔ rawBud p z' q'.val.2.1.tree.exitWord := by
  have ht := (X.exteriorRecord_continuation he hf hF i q z).symm.trans
    ((congrArg Prod.snd hx).trans (X.exteriorRecord_continuation he hf hF i q' z'))
  have hdir := X.supported_samples_exit_direction he hf hF i q q' hz hz'
  simpa only [List.append_nil] using continuation_rawBud_iff _ _ p
    ((q.val.2.1.mem_event z).mp hz).1 ((q'.val.2.1.mem_event z').mp hz').1 ht hdir []

end PhysicalGluingSource

section Physical

variable {z : MarkedSample d} (H : SampleNames p z)

private abbrev particleColony (x : Particle z.1.1) := colonyOf 0 z.1 (marking p z) x

omit [NeZero d] in
private theorem prefix_agreement_or_edge {x y u v : Particle z.1.1} {j : ℕ}
    (h : v.val = u.val ++ [j]) (hxy : ParticleAdj x y) :
    ((v.val <+: x.val) ↔ (v.val <+: y.val)) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have step {x y : Particle z.1.1} {i : ℕ} (hxy : y.val = x.val ++ [i]) :
      ((v.val <+: x.val) ↔ (v.val <+: y.val)) ∨ (x = u ∧ y = v) := by
    by_cases he : y = v
    · right
      have hh := hxy.symm.trans (congrArg Subtype.val he |>.trans h)
      exact ⟨Subtype.ext (List.append_singleton_inj.mp hh).1, he⟩
    · left
      rw [hxy]
      exact (gluingPrivate% prefix_before_child) (fun h' ↦ he (Subtype.ext (hxy.trans h')))
  rcases hxy with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact (step hi).imp id Or.inl
  · exact (step hi).imp Iff.symm (fun h' ↦ Or.inr h'.symm)

private theorem sameColony_below {u v x y : Particle z.1.1} {j : ℕ}
    (hj : v.val = u.val ++ [j])
    (hne : particleColony (p := p) u ≠ particleColony (p := p) v)
    (h : particleColony (p := p) x = particleColony (p := p) y) :
    (v.val <+: x.val) ↔ (v.val <+: y.val) := by
  let below : MarkedColony p z → Prop :=
    Quot.lift (fun t : Particle z.1.1 ↦ v.val <+: t.val) fun a b hb ↦ by
      rcases prefix_agreement_or_edge (z := z) hj hb.1 with hh | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact propext hh
      · exact (hne (Quot.sound hb)).elim
      · exact (hne (Quot.sound hb).symm).elim
  exact iff_of_eq (congrArg below h)

private theorem sameColony_child_iff {u v : Particle z.1.1} {j : ℕ}
    (hj : v.val = u.val ++ [j]) :
    particleColony (p := p) u = particleColony (p := p) v ↔
      IsBud 0 z.1 (marking p z) u ∨ IsBud 0 z.1 (marking p z) v := by
  refine ⟨?_, fun h ↦ Quot.sound ⟨Or.inl ⟨j, hj⟩, h⟩⟩
  intro h
  by_contra hbad
  let below : MarkedColony p z → Prop :=
    Quot.lift (fun t : Particle z.1.1 ↦ v.val <+: t.val) fun a b hb ↦ by
      rcases prefix_agreement_or_edge (z := z) hj hb.1 with hh | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact propext hh
      · exact (hbad hb.2).elim
      · exact (hbad hb.2.symm).elim
  have hup : v.val <+: u.val := show below (particleColony (p := p) u) from h.symm ▸ List.prefix_refl _
  have hl := hup.length_le
  simp [hj] at hl

private theorem particleEdge_unique {x y u v : Particle z.1.1} (huv : ParticleAdj u v)
    (hne : particleColony (p := p) u ≠ particleColony (p := p) v) (hxy : ParticleAdj x y)
    (hx : particleColony (p := p) x = particleColony (p := p) u)
    (hy : particleColony (p := p) y = particleColony (p := p) v) : x = u ∧ y = v := by
  have child {u v x y : Particle z.1.1} {j : ℕ} (hj : v.val = u.val ++ [j])
      (hne : particleColony (p := p) u ≠ particleColony (p := p) v) (ha : ParticleAdj x y)
      (hx : particleColony (p := p) x = particleColony (p := p) u)
      (hy : particleColony (p := p) y = particleColony (p := p) v) :
      x = u ∧ y = v := by
    have nv : ¬v.val <+: u.val := fun h ↦ by
      have hl := h.length_le
      simp [hj] at hl
    have nx : ¬v.val <+: x.val := fun h ↦ nv ((sameColony_below hj hne hx).mp h)
    have py : v.val <+: y.val := (sameColony_below hj hne hy).mpr (List.prefix_refl _)
    rcases prefix_agreement_or_edge (z := z) hj ha with hh | hh | ⟨rfl, rfl⟩
    · exact (nx (hh.mpr py)).elim
    · exact hh
    · exact (hne hx.symm).elim
  rcases huv with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact child hj hne hxy hx hy
  · exact (child hj hne.symm hxy.symm hy hx).symm

private theorem incidenceDirection_child {x y : Particle z.1.1} {j : ℕ}
    (hy : y.val = x.val ++ [j]) (h : particleColony (p := p) y ≠ particleColony (p := p) x) :
    (Incidence.edge x y (Or.inl ⟨j, hy⟩) rfl h).direction 0 z.1 (marking p z) = z.1.2 y.val := by
  exact ite_eq_left (by rw [hy]; simp)

private theorem particleEdge_direction {x y : Particle z.1.1}
    (ha : ParticleAdj x y) (hne : particleColony (p := p) y ≠ particleColony (p := p) x) :
    colonySite 0 z.1 (marking p z) (particleColony (p := p) x) +
        dirVec ((Incidence.edge x y ha rfl hne).direction 0 z.1 (marking p z)) =
      colonySite 0 z.1 (marking p z) (particleColony (p := p) y) := by
  let I : Incidence 0 z.1 (marking p z) (particleColony (p := p) x) := .edge x y ha rfl hne
  have hx := colonySite_core 0 z.1 (marking p z) (I.carrier_isCore 0 z.1 (marking p z))
  have hy := colonySite_core 0 z.1 (marking p z)
    (Incidence.carrier_isCore 0 z.1 (marking p z) (.edge y x ha.symm rfl hne.symm))
  change colonySite 0 z.1 (marking p z) (particleColony (p := p) x) = position 0 z.1.2 x.val at hx
  change colonySite 0 z.1 (marking p z) (particleColony (p := p) y) = position 0 z.1.2 y.val at hy
  rw [hx, hy]
  rcases ha with ⟨j, he⟩ | ⟨j, he⟩
  · rw [incidenceDirection_child he hne, he, position_child]
  · have hnot : ¬(y.val.dropLast = x.val ∧ y.val ≠ []) := by
      rintro ⟨he', he''⟩
      have hl := congrArg List.length (List.dropLast_append_getLast he'')
      rw [he', he] at hl
      simp at hl
    change position 0 z.1.2 x.val +
      dirVec (if y.val.dropLast = x.val ∧ y.val ≠ [] then z.1.2 y.val
        else ((z.1.2 x.val).1, !(z.1.2 x.val).2)) = _
    rw [ite_eq_right hnot, dirVec_flip, he, position_child]
    exact add_neg_cancel_right _ _

private def physicalIncidenceLabel {K : MarkedColony p z} (j : Incidence 0 z.1 (marking p z) K) : ℕ :=
  match j with
  | .formalRoot _ => 0
  | .edge _ y _ _ _ => H.colonySlot (particleColony (p := p) y) + 1

private theorem physicalIncidenceLabel_injective (K : MarkedColony p z) :
    Function.Injective (physicalIncidenceLabel H (K := K)) := by
  intro u v h
  cases u with
  | formalRoot => cases v <;> first | rfl | simp [physicalIncidenceLabel] at h
  | edge x y hxy hx hy =>
    cases v with
    | formalRoot => simp [physicalIncidenceLabel] at h
    | edge w t hwt hw ht =>
      have hyt : particleColony (p := p) t = particleColony (p := p) y :=
        H.colonySlot_injective (Nat.succ.inj h.symm)
      obtain ⟨rfl, rfl⟩ := particleEdge_unique hxy (fun hh ↦ hy (hh.symm.trans hx))
        hwt (hw.trans hx.symm) hyt
      rfl

private theorem readingLabel_iff {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (u : r.1.tree.parents) (x : Particle z.1.1) (hx : x.val = u.val) :
    H.colonySlot (particleColony (p := p) x) = (r.2 u).val := by
  exact (H.fits_iff _ _).mp ((endQuery_iff p z x _).mp (hx.symm ▸ hr.2.2.2 u))

private theorem readingRoot_eq {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) :
    (readingRoot r).val = H.colonySlot (particleColony (p := p) (Colonies.root z.1.1)) :=
  (readingLabel_iff H hr _ _ rfl).symm

omit [NeZero d] in
private theorem prefix_prev {r : Reading C d} {w : List ℕ} {i : ℕ}
    (hw : w ++ [i] ∈ r.1.tree.parents) : w ∈ r.1.tree.parents := by
  obtain ⟨hp, hn⟩ := (r.1.tree.rootSide _).mp hw
  exact (r.1.tree.rootSide w).mpr
    ⟨Descriptive.Tree.mem_of_append hp, fun h ↦ hn (h.trans (List.prefix_append ..))⟩

include H in
private theorem sameSlot_below {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    {u v x y : r.1.tree.parents} {j : ℕ} (hj : v.val = u.val ++ [j]) (hne : r.2 u ≠ r.2 v)
    (h : r.2 x = r.2 y) : (v.val <+: x.val) ↔ (v.val <+: y.val) := by
  let P := (readingPrivate% prefixParticle) hr.1
  have hs (w : r.1.tree.parents) :
      H.colonySlot (particleColony (p := p) (P w)) = (r.2 w).val :=
    readingLabel_iff H hr w (P w) rfl
  have hn : particleColony (p := p) (P u) ≠ particleColony (p := p) (P v) :=
    fun he ↦ hne (Subtype.ext ((hs u).symm.trans ((congrArg H.colonySlot he).trans (hs v))))
  exact sameColony_below hj hn (H.colonySlot_injective
    ((hs x).trans ((congrArg Subtype.val h).trans (hs y).symm)))

include H in
/-- Each named colony has a unique entry address, ancestral to all of
its addresses in the finite prefix. At a nonroot entry the parent has a
different owner, so the entry is a core. -/
theorem physicalReading_entry (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) :
    ∃! u : r.1.tree.parents, IsReadingCore p r a u ∧
      ∀ v : r.1.tree.parents, r.2 v = a → u.val <+: v.val := by
  obtain ⟨v, hv⟩ := exists_readingCore W H hc hr a
  have hex : ∃ n, ∃ u : r.1.tree.parents, r.2 u = a ∧ u.val.length = n :=
    ⟨v.val.length, v, hv.1, rfl⟩
  obtain ⟨u, hu, hlen⟩ := Nat.find_spec hex
  have hmin (v : r.1.tree.parents) (hv : r.2 v = a) : u.val.length ≤ v.val.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨v, hv, rfl⟩
  have proof : IsReadingCore p r a u ∧ ∀ v : r.1.tree.parents, r.2 v = a → u.val <+: v.val := by
    by_cases hn : u.val = []
    · refine ⟨⟨hu, fun h ↦ h.1 hn⟩, fun v _ ↦ ?_⟩
      rw [hn]
      exact List.nil_prefix
    · let j := u.val.getLast hn
      have hu' : u.val.dropLast ++ [j] = u.val := List.dropLast_append_getLast hn
      let x : r.1.tree.parents := ⟨u.val.dropLast, prefix_prev (hu'.symm ▸ u.property)⟩
      have hx : r.2 x ≠ r.2 u := by
        intro he
        have hh := hmin x (he.trans hu)
        have hl := congrArg List.length hu'
        change u.val.length ≤ u.val.dropLast.length at hh
        simp only [List.length_append, List.length_singleton] at hl
        omega
      refine ⟨⟨hu, ?_⟩, fun v hv ↦ (sameSlot_below H hr hu'.symm hx (hu.trans hv.symm)).mp
        (List.prefix_refl _)⟩
      let P := (readingPrivate% prefixParticle) hr.1
      have hne : particleColony (p := p) (P x) ≠ particleColony (p := p) (P u) := by
        intro he
        apply hx
        apply Subtype.ext
        rw [← readingLabel_iff H hr x (P x) rfl, ← readingLabel_iff H hr u (P u) rfl, he]
      let hi : Incidence 0 z.1 (marking p z) (particleColony (p := p) (P u)) :=
        .edge (P u) (P x) (Or.inr ⟨j, hu'.symm⟩) rfl hne
      intro hb
      have hcore := hi.carrier_isCore 0 z.1 (marking p z)
      change ¬IsBud 0 z.1 (marking p z) (P u) at hcore
      exact hcore ((rawBud_iff p z u.val (P u).property).mp
        (((readingPrivate% prefixBud_iff) p hr.1 u).mp hb))
  exact ⟨u, proof, fun w hw ↦ Subtype.ext ((hw.2 u hu).eq_of_length_le
    (proof.2 w hw.1.1).length_le)⟩

section EntryRows

variable (W : BudWeights p d) {B : Finset ℕ} (hc : z ∈ selected W B C)
  {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)

private def entryAddress (a : C.inside) : r.1.tree.parents :=
  (physicalReading_entry H W hc hr a).exists.choose

private theorem entryAddress_spec (a : C.inside) :
    IsReadingCore p r a (entryAddress H W hc hr a) ∧
      ∀ w : r.1.tree.parents, r.2 w = a → (entryAddress H W hc hr a).val <+: w.val :=
  (physicalReading_entry H W hc hr a).exists.choose_spec

private theorem entryAddress_of_cross {u v : r.1.tree.parents} {j : ℕ}
    (hj : v.val = u.val ++ [j]) (hne : r.2 u ≠ r.2 v) :
    entryAddress H W hc hr (r.2 v) = v := by
  let a := entryAddress H W hc hr (r.2 v)
  have ha := entryAddress_spec H W hc hr (r.2 v)
  have hp : a.val <+: v.val := ha.2 v rfl
  have hq := (sameSlot_below H hr hj hne ha.1.1).mpr (List.prefix_refl _)
  exact Subtype.ext (hp.eq_of_length_le hq.length_le)

private def entryRows (a : C.inside) : Finset (List ℕ) :=
  (r.1.tree.parents.attach.filter (fun w ↦ r.2 w = a)).image
    (fun w ↦ w.val.drop (entryAddress H W hc hr a).val.length)

private theorem entryRows_iff (a : C.inside) (w : List ℕ) :
    w ∈ entryRows H W hc hr a ↔
      ∃ u : r.1.tree.parents, r.2 u = a ∧ (entryAddress H W hc hr a).val ++ w = u.val := by
  let base := entryAddress H W hc hr a
  change (w ∈ (r.1.tree.parents.attach.filter (fun u ↦ r.2 u = a)).image
    (fun u ↦ u.val.drop base.val.length)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨s, hs⟩ := (entryAddress_spec H W hc hr a).2 u hu
    have hdrop : u.val.drop base.val.length = s := by
      change base.val ++ s = u.val at hs
      rw [← hs, List.drop_left]
    exact ⟨u, hu, (congrArg (base.val ++ ·) (he.symm.trans hdrop)).trans hs⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, by rw [← he, List.drop_left]⟩

private theorem entryRows_root (a : C.inside) : [] ∈ entryRows H W hc hr a :=
  (entryRows_iff H W hc hr a []).mpr
    ⟨entryAddress H W hc hr a, (entryAddress_spec H W hc hr a).1.1, List.append_nil _⟩

private theorem entryRows_prev (a : C.inside) {w : List ℕ} {j : ℕ}
    (hw : w ++ [j] ∈ entryRows H W hc hr a) : w ∈ entryRows H W hc hr a := by
  let base := entryAddress H W hc hr a
  obtain ⟨v, hv, he⟩ := (entryRows_iff H W hc hr a _).mp hw
  have haddr : (base.val ++ w) ++ [j] = v.val := (List.append_assoc ..).trans he
  let u : r.1.tree.parents := ⟨base.val ++ w, prefix_prev (haddr.symm ▸ v.property)⟩
  have hu : r.2 u = a := by
    by_contra! hh
    have hentry := entryAddress_of_cross H W hc hr (u := u) haddr.symm (fun h ↦ hh (h.trans hv))
    have hlen : base.val.length = v.val.length := by
      simpa only [hv] using congrArg (fun x : r.1.tree.parents ↦ x.val.length) hentry
    simp only [← haddr, List.length_append, List.length_singleton] at hlen
    omega
  exact (entryRows_iff H W hc hr a w).mpr ⟨u, hu, rfl⟩

private def globalRow (a : C.inside) (u : entryRows H W hc hr a) : r.1.tree.parents :=
  ((entryRows_iff H W hc hr a u.val).mp u.property).choose

private theorem globalRow_spec (a : C.inside) (u : entryRows H W hc hr a) :
    r.2 (globalRow H W hc hr a u) = a ∧
      (entryAddress H W hc hr a).val ++ u.val = (globalRow H W hc hr a u).val :=
  ((entryRows_iff H W hc hr a u.val).mp u.property).choose_spec

private theorem entryRows_parity (a : C.inside) (u : entryRows H W hc hr a) :
    rawBud p z (globalRow H W hc hr a u).val ↔ Odd u.val.length := by
  obtain ⟨w, hw⟩ := u
  induction w using List.reverseRecOn with
  | nil =>
    have he := (globalRow_spec H W hc hr a ⟨[], hw⟩).2
    rw [List.append_nil] at he
    have no := (entryAddress_spec H W hc hr a).1.2
    change rawBud p z (globalRow H W hc hr a ⟨[], hw⟩).val ↔ Odd 0
    rw [← he]
    exact iff_of_false (fun h ↦ no (((readingPrivate% prefixBud_iff) p hr.1 _).mpr h)) Nat.not_odd_zero
  | append_singleton w j ih =>
    let u : entryRows H W hc hr a := ⟨w, entryRows_prev H W hc hr a hw⟩
    let v : entryRows H W hc hr a := ⟨w ++ [j], hw⟩
    let x := (readingPrivate% prefixParticle) hr.1 (globalRow H W hc hr a u)
    let y := (readingPrivate% prefixParticle) hr.1 (globalRow H W hc hr a v)
    have hxy : y.val = x.val ++ [j] := by
      change (globalRow H W hc hr a v).val = (globalRow H W hc hr a u).val ++ [j]
      rw [← (globalRow_spec H W hc hr a v).2, ← (globalRow_spec H W hc hr a u).2]
      exact (List.append_assoc ..).symm
    have hcol : particleColony (p := p) x = particleColony (p := p) y := by
      apply H.colonySlot_injective
      rw [readingLabel_iff H hr _ x rfl, readingLabel_iff H hr _ y rfl,
        (globalRow_spec H W hc hr a u).1, (globalRow_spec H W hc hr a v).1]
    have halt : IsBud 0 z.1 (marking p z) y ↔ ¬IsBud 0 z.1 (marking p z) x :=
      ⟨fun hy ↦ adjacent_not_both_buds 0 z.1 (marking p z) (Or.inr ⟨j, hxy⟩) hy,
        fun hx ↦ ((sameColony_child_iff hxy).mp hcol).resolve_left hx⟩
    have hb : rawBud p z y.val ↔ ¬rawBud p z x.val :=
      (rawBud_iff p z _ y.property).trans (halt.trans (not_congr (rawBud_iff p z _ x.property).symm))
    change rawBud p z y.val ↔ Odd (w ++ [j]).length
    rw [hb]
    change ¬rawBud p z (globalRow H W hc hr a ⟨w, u.property⟩).val ↔ _
    rw [ih u.property]
    simp [Nat.odd_add]

include H W hc hr in
/-- The physical plane rows at a slot form a rooted local tree, and their
bud status is determined by local depth. This reads the local configurations
of paper lines 1777–1784 without changing the original plane order. -/
theorem physicalReading_localRows (a : C.inside) :
    ∃ (base : r.1.tree.parents) (P : Finset (List ℕ)),
      IsReadingCore p r a base ∧ [] ∈ P ∧ (∀ w j, w ++ [j] ∈ P → w ∈ P) ∧
      (∀ u, u ∈ P ↔ ∃ w : r.1.tree.parents, r.2 w = a ∧
        base.val ++ u = w.val) ∧
      ∀ u ∈ P, rawBud p z (base.val ++ u) ↔ Odd u.length := by
  refine ⟨entryAddress H W hc hr a, entryRows H W hc hr a, (entryAddress_spec H W hc hr a).1,
    entryRows_root H W hc hr a, fun _ _ ↦ entryRows_prev H W hc hr a, entryRows_iff H W hc hr a, ?_⟩
  intro u hu
  rw [(globalRow_spec H W hc hr a ⟨u, hu⟩).2]
  exact entryRows_parity H W hc hr a ⟨u, hu⟩

end EntryRows

omit [NeZero d] in
private theorem readingBond_intro {r : Reading C d} (u v : r.1.tree.parents)
    {a b : C.inside} (ha : r.2 u = a) (hb : r.2 v = b) (hne : a ≠ b)
    (hadj : addressAdj u.val v.val) : (slotGraph C (readingTree C r)).Adj a b := by
  refine ⟨hne, ?_⟩
  have hor : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h))
  rcases hor with h | h
  · simp only [slotBondLabel, min_eq_left h.le, max_eq_right h.le, readingTree,
      Finset.mem_filter, Nat.unpair_pair]
    exact ⟨Finset.mem_image.mpr ⟨(a.val, b.val), Finset.mem_product.mpr ⟨a.property, b.property⟩, rfl⟩,
      h, u, v, hadj, congrArg Subtype.val ha, congrArg Subtype.val hb⟩
  · simp only [slotBondLabel, min_eq_right h.le, max_eq_left h.le, readingTree,
      Finset.mem_filter, Nat.unpair_pair]
    exact ⟨Finset.mem_image.mpr ⟨(b.val, a.val), Finset.mem_product.mpr ⟨b.property, a.property⟩, rfl⟩,
      h, v, u, Or.symm hadj, congrArg Subtype.val hb, congrArg Subtype.val ha⟩

include H in
private theorem rootedPath_reading {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (hT : (slotGraph C (readingTree C r)).IsTree) (u : r.1.tree.parents) :
    ∀ a ∈ ((gluingPrivate% rootedPath) hT (readingRoot r) (r.2 u)).support,
      ∃ w : r.1.tree.parents, w.val <+: u.val ∧ r.2 w = a := by
  obtain ⟨w, hw⟩ := u
  induction w using List.reverseRecOn with
  | nil =>
    change ∀ a ∈ ((gluingPrivate% rootedPath) hT (readingRoot r) (readingRoot r)).support, _
    let o := readingRoot r
    have he : (gluingPrivate% rootedPath) hT o o = .nil :=
      (hT.existsUnique_path o o).unique ((gluingPrivate% rootedPath_isPath) hT o o)
        SimpleGraph.Walk.IsPath.nil
    rw [show (gluingPrivate% rootedPath) hT (readingRoot r) (readingRoot r) = .nil from he]
    intro a ha
    exact ⟨⟨[], hw⟩, List.prefix_refl _, (List.mem_singleton.mp ha).symm⟩
  | append_singleton w j ih =>
    let u : r.1.tree.parents := ⟨w, prefix_prev hw⟩
    let v : r.1.tree.parents := ⟨w ++ [j], hw⟩
    let o := readingRoot r
    let a := r.2 u
    let b := r.2 v
    change ∀ t ∈ ((gluingPrivate% rootedPath) hT o b).support, _
    by_cases he : a = b
    · rw [← he]
      intro t ht
      obtain ⟨x, hx, hslot⟩ := ih u.property t ht
      exact ⟨x, hx.trans (List.prefix_append ..), hslot⟩
    · have hab := readingBond_intro u v rfl rfl he (Or.inl ⟨j, rfl⟩)
      have hn : b ∉ ((gluingPrivate% rootedPath) hT o a).support := by
        intro h
        obtain ⟨x, hx, hslot⟩ := ih u.property b h
        have hh := (sameSlot_below H hr (u := u) (v := v) (j := j) rfl he hslot).mpr (List.prefix_refl _)
        have hlen := (hh.trans hx).length_le
        change (w ++ [j]).length ≤ w.length at hlen
        simp at hlen
      have ha := (gluingPrivate% rootedPath_isPath) hT o a
      have hb := (gluingPrivate% rootedPath_isPath) hT o b
      have hpath := (hT.existsUnique_path o b).unique hb (ha.concat hn hab)
      rw [hpath, SimpleGraph.Walk.support_concat]
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨x, hx, hslot⟩ := ih u.property t ht
        exact ⟨x, hx.trans (List.prefix_append ..), hslot⟩
      · exact ⟨v, List.prefix_refl _, (List.mem_singleton.mp ht).symm⟩

include H in
/-- A physical child in a different colony advances the rooted named
route by exactly that child's incidence label. -/
theorem physicalReading_route_child {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (hT : (slotGraph C (readingTree C r)).IsTree) {u v : r.1.tree.parents} {j : ℕ}
    (hj : v.val = u.val ++ [j]) (hne : r.2 u ≠ r.2 v) :
    (gluingPrivate% slotRoute) hT (readingRoot r) (r.2 v) =
      (gluingPrivate% slotRoute) hT (readingRoot r) (r.2 u) ++ [(r.2 v).val + 1] := by
  let o := readingRoot r
  let a := r.2 u
  let b := r.2 v
  have hab := readingBond_intro u v rfl rfl hne (Or.inl ⟨j, hj⟩)
  have hn : b ∉ ((gluingPrivate% rootedPath) hT o a).support := by
    intro h
    obtain ⟨x, hx, hslot⟩ := rootedPath_reading H hr hT u b h
    have hh := (sameSlot_below H hr hj hne hslot).mpr (List.prefix_refl _)
    have hl := (hh.trans hx).length_le
    simp [hj] at hl
  have ha := (gluingPrivate% rootedPath_isPath) hT o a
  have hb := (gluingPrivate% rootedPath_isPath) hT o b
  exact (gluingPrivate% route_append_of_path_concat) hT o hab
    ((hT.existsUnique_path o b).unique hb (ha.concat hn hab))

private theorem physicalIncidenceLabel_mem (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) {K : MarkedColony p z} (hK : H.colonySlot K = a.val)
    (j : Incidence 0 z.1 (marking p z) K) :
    physicalIncidenceLabel H j ∈ readingInventory r a := by
  have hk := (isReadingIncidence_iff W H hc hr a K hK (incidenceKey z.1 (marking p z) j)).mpr ⟨j, rfl⟩
  apply (gluingPrivate% mem_slotInventory).mpr
  cases j with
  | formalRoot hx =>
    exact Or.inr (Or.inl ⟨Subtype.ext (hK.symm.trans
      ((congrArg H.colonySlot hx).symm.trans (readingRoot_eq H hr).symm)), rfl⟩)
  | edge x y hxy hx hy =>
    obtain ⟨u, hu, hu', _, h⟩ := hk
    rcases h with ⟨v, hv, hv'⟩ | hv
    · exact Or.inl ⟨r.2 v, readingBond_intro u v hu' rfl
        (fun hh ↦ hv' hh.symm) (by simpa only [hu, hv] using (show addressAdj x.val y.val from hxy)),
          congrArg (· + 1) (readingLabel_iff H hr v y hv.symm).symm⟩
    · have drop : x.val = r.1.tree.exitWord.dropLast := by
        rcases hxy with ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [← hv, hj, List.dropLast_concat]
        · have hn := ((r.1.tree.rootSide u.val).mp u.property).2
          exact (hn ⟨[j], by rw [hu, ← hv, hj]⟩).elim
      have ha := (H.fits_iff _ _).mp ((endQuery_iff p z x _).mp (drop.symm ▸ hr.2.1))
      have hb := (H.fits_iff _ _).mp ((endQuery_iff p z y _).mp (hv.symm ▸ hr.2.2.1))
      exact Or.inr (Or.inr ⟨hK.symm.trans (hx ▸ ha), congrArg (· + 1) hb⟩)

private theorem physicalExit (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r) :
    ∃ x y : Particle z.1.1,
      x.val = r.1.tree.exitWord.dropLast ∧ y.val = r.1.tree.exitWord ∧ ParticleAdj x y ∧
      H.colonySlot (particleColony (p := p) x) = C.near ∧
      H.colonySlot (particleColony (p := p) y) = C.far ∧
      particleColony (p := p) y ≠ particleColony (p := p) x := by
  let t := r.1.tree
  let j := t.exitWord.getLast t.exit_nonempty
  have he : t.exitWord.dropLast ++ [j] = t.exitWord := List.dropLast_append_getLast t.exit_nonempty
  have hs := ((r.1.mem_event z).mp hr.1).1.1
  let y : Particle z.1.1 := ⟨t.exitWord, hs ▸ spine_mem_kestenTree z.1.1 t.exitWord.length⟩
  have hparent : t.exitWord.dropLast ++ [j] ∈ kestenTree z.1.1 := by
    rw [he]
    exact y.property
  let x : Particle z.1.1 := ⟨t.exitWord.dropLast, Descriptive.Tree.mem_of_append hparent⟩
  have hx := (H.fits_iff _ _).mp ((endQuery_iff p z x _).mp hr.2.1)
  have hy := (H.fits_iff _ _).mp ((endQuery_iff p z y _).mp hr.2.2.1)
  refine ⟨x, y, rfl, rfl, Or.inl ⟨j, he.symm⟩, hx, hy, fun h ↦ ?_⟩
  have eq := hy.symm.trans ((congrArg H.colonySlot h).trans hx)
  exact hc.1.2.2.2.2.1 (eq.symm ▸ hc.1.2.2.2.1)

private theorem physicalIncidenceLabel_surj (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) {K : MarkedColony p z} (hK : H.colonySlot K = a.val) {j : ℕ}
    (hj : j ∈ readingInventory r a) : ∃ u, physicalIncidenceLabel H (K := K) u = j := by
  rcases (gluingPrivate% mem_slotInventory).mp hj with ⟨b, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [readingTree_eq W H hc hr] at h
    obtain ⟨_, x, y, hxy, hx, hy⟩ := ((gluingPrivate% slotGraph_internal_adj_iff) H).mp h
    have hxK := H.colonySlot_injective (hx.trans hK.symm)
    exact ⟨.edge x y hxy hxK (fun he ↦ h.1 (Subtype.ext (hK.symm.trans
      ((congrArg H.colonySlot he).symm.trans hy)))), congrArg (· + 1) hy⟩
  · exact ⟨.formalRoot (H.colonySlot_injective ((readingRoot_eq H hr).symm.trans
      ((congrArg Subtype.val h).symm.trans hK.symm))), rfl⟩
  · obtain ⟨x, y, _, _, hadj, hx, hy, hne⟩ := physicalExit H W hc hr
    have hxK := H.colonySlot_injective (hx.trans (hK.trans h).symm)
    exact ⟨.edge x y hadj hxK (fun he ↦ hne (he.trans hxK.symm)), congrArg (· + 1) hy⟩

private def physicalLabelEquiv (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) {K : MarkedColony p z} (hK : H.colonySlot K = a.val) :
    Incidence 0 z.1 (marking p z) K ≃ readingInventory r a :=
  Equiv.ofBijective
    (fun j ↦ ⟨physicalIncidenceLabel H j, physicalIncidenceLabel_mem H W hc hr a hK j⟩)
    ⟨fun _ _ h ↦ physicalIncidenceLabel_injective H K (congrArg Subtype.val h), fun j ↦
      (physicalIncidenceLabel_surj H W hc hr a hK j.property).elim
        (fun u hu ↦ ⟨u, Subtype.ext hu⟩)⟩

private theorem physicalIncidenceDirection (a : C.inside) {K : MarkedColony p z}
    (hK : H.colonySlot K = a.val) (j : Incidence 0 z.1 (marking p z) K) :
    namedIncidenceDirection a (physicalIncidenceLabel H j) = j.direction 0 z.1 (marking p z) := by
  cases j with
  | formalRoot _ => exact ite_eq_left rfl
  | edge x y hxy hx hy =>
    apply named_direction_eq
    have hx' := (H.slot_spec (particleColony (p := p) x)).1
    have hy' := (H.slot_spec (particleColony (p := p) y)).1
    have hxa : colonySite 0 z.1 (marking p z) (particleColony (p := p) x) = (PublicData.slot d a.val).1 := by
      simpa only [hx, hK] using hx'
    rw [← hxa, ← hy']
    exact particleEdge_direction hxy (fun he ↦ hy (he.trans hx))

private theorem physicalIncidenceLabel_of_key {r : Reading C d}
    (hr : z ∈ readingEvent (p := p) C r) {K : MarkedColony p z}
    (j : Incidence 0 z.1 (marking p z) K) (u : List ℕ) (v : r.1.tree.parents)
    (h : incidenceKey z.1 (marking p z) j = some (u, v.val)) :
    physicalIncidenceLabel H j = (r.2 v).val + 1 := by
  cases j with
  | formalRoot => contradiction
  | edge x y _ _ _ =>
    exact congrArg (· + 1) (readingLabel_iff H hr v y (congrArg Prod.snd (Option.some.inj h)))

private theorem candidateKey_eq (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (a : C.inside) {K : MarkedColony p z} (hK : H.colonySlot K = a.val)
    (j : Incidence 0 z.1 (marking p z) K) :
    candidateIncidenceKey r a (physicalIncidenceLabel H j) = incidenceKey z.1 (marking p z) j := by
  have hkey := isReadingIncidence_iff W H hc hr a K hK
  have hk := (hkey _).mpr ⟨j, rfl⟩
  cases j with
  | formalRoot => simp [physicalIncidenceLabel, candidateIncidenceKey, incidenceKey]
  | edge x y hxy hx hy =>
    let l := H.colonySlot (particleColony (p := p) y) + 1
    obtain ⟨u, hu, hu', hadj, h⟩ := hk
    change candidateIncidenceKey r a l = _
    rw [candidateIncidenceKey, ite_eq_right (show l ≠ 0 by simp [l])]
    rcases h with ⟨v, hv, hv'⟩ | hv
    · have hl : (r.2 v).val + 1 = l := congrArg (· + 1) (readingLabel_iff H hr v y hv.symm).symm
      have hne : l ≠ C.far + 1 := fun hh ↦ hc.1.2.2.2.2.1 (Nat.succ.inj (hl.trans hh) ▸ (r.2 v).property)
      let existsPair : ∃ u v : r.1.tree.parents,
          r.2 u = a ∧ (r.2 v).val + 1 = l ∧ addressAdj u.val v.val :=
        ⟨u, v, hu', hl, by simpa only [hu, hv] using hadj⟩
      rw [ite_eq_right hne, dite_eq_left existsPair]
      let u' := existsPair.choose
      let v' := existsPair.choose_spec.choose
      have spec := existsPair.choose_spec.choose_spec
      have hdiff : r.2 v' ≠ a := by
        intro he
        have eq := Nat.succ.inj (hl.trans spec.2.1.symm)
        exact hv' ((Subtype.ext eq).trans he)
      obtain ⟨i, hi⟩ := (hkey (some (u'.val, v'.val))).mp
        ⟨u', rfl, spec.1, spec.2.2, Or.inl ⟨v', rfl, hdiff⟩⟩
      have hil := (physicalIncidenceLabel_of_key H hr i u'.val v' hi).trans spec.2.1
      have heq := physicalIncidenceLabel_injective H K (show physicalIncidenceLabel H i =
        physicalIncidenceLabel H (.edge x y hxy hx hy) from hil)
      exact hi.symm.trans (congrArg (incidenceKey z.1 (marking p z)) heq)
    · have hy_far := (H.fits_iff _ _).mp ((endQuery_iff p z y _).mp (hv.symm ▸ hr.2.2.1))
      have hparent : x.val = r.1.tree.exitWord.dropLast := by
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hxy
        · rw [← hv, hj, List.dropLast_concat]
        · exact (((r.1.tree.rootSide u.val).mp u.property).2
            ⟨[j], by rw [hu, ← hv, hj]⟩).elim
      rw [ite_eq_left (show l = C.far + 1 from congrArg (· + 1) hy_far)]
      exact congrArg some (Prod.ext hparent.symm hv.symm)

private theorem orderLabels_rank (I : Finset ℕ) (f : ℕ → ℕ) (h : Set.InjOn f I) (j : I) :
    (orderLabels I f h j).val = (I.image f).sort.idxOf (f j.val) := by
  unfold orderLabels
  change (((I.image f).orderIsoOfFin (Finset.card_image_of_injOn h)).symm ⟨f j.val, _⟩).val = _
  rw [Finset.orderIsoOfFin_symm_apply]

private theorem canonical_rank (K : MarkedColony p z) [Finite (Incidence 0 z.1 (marking p z) K)]
    (j : Incidence 0 z.1 (marking p z) K) :
    ((canonicalLabels z.1 (marking p z) K).incidence.symm j).val =
      (incidenceCodes z.1 (marking p z) K).sort.idxOf
        (Encodable.encode (incidenceKey z.1 (marking p z) j)) := by
  let T := incidenceCodes z.1 (marking p z) K
  change ((T.orderIsoOfFin rfl).symm ((keyEquiv z.1 (marking p z) K) j)).val = _
  rw [Finset.orderIsoOfFin_symm_apply]
  rfl

private theorem decodedColour_iff (W : BudWeights p d) {B : Finset ℕ}
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (hCore : ∀ a, ∃ u, IsReadingCore p r a u) (a : C.inside)
    {K : MarkedColony p z} (hK : H.colonySlot K = a.val) (j : Incidence 0 z.1 (marking p z) K) :
    let V := readingSeedDecoder r hCore
    physicalIncidenceLabel H j ∈ V.readColour W a
      ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)) ↔ j ∈ fixedAt W z K := by
  let V := readingSeedDecoder r hCore
  let E := physicalLabelEquiv H W hc hr a hK
  let I := readingInventory r a
  let code := fun i ↦ Encodable.encode (candidateIncidenceKey r a i)
  let _ : Finite (Incidence 0 z.1 (marking p z) K) := Finite.of_injective E E.injective
  let L := canonicalLabels z.1 (marking p z) K
  have hcKey (i) : code (E i).val = Encodable.encode (incidenceKey z.1 (marking p z) i) :=
    congrArg Encodable.encode (candidateKey_eq H W hc hr a hK i)
  have hInj : Set.InjOn code I := by
    intro i hi j hj h
    obtain ⟨x, hx⟩ := E.surjective ⟨i, hi⟩
    obtain ⟨y, hy⟩ := E.surjective ⟨j, hj⟩
    have he : code (E x).val = code (E y).val := by simpa only [hx, hy] using h
    have hxy := incidenceKey_injective z.1 (marking p z)
      (Encodable.encode_injective ((hcKey x).symm.trans (he.trans (hcKey y))))
    exact congrArg Subtype.val (hx.symm.trans ((congrArg E hxy).trans hy))
  have hcodes : I.image code = incidenceCodes z.1 (marking p z) K := by
    ext i
    rw [Finset.mem_image, incidenceCodes_spec]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨x, hx⟩ := E.surjective ⟨j, hj⟩
      exact ⟨x, (hcKey x).symm.trans ((congrArg (code ∘ Subtype.val) hx).trans h)⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (E x).property, (hcKey x).trans hx⟩
  have hcanon (x : Incidence 0 z.1 (marking p z) K) :
      V.canonical a (E x).val = (L.incidence.symm x).val := by
    change (canonicalOrder r a).extendSubtype (E x).val = _
    rw [Equiv.extendSubtype_apply_of_mem _ _ (E x).property]
    change (canonicalOrder r a (E x)).val = _
    rw [canonicalOrder, dite_eq_left hInj, orderLabels_rank, hcodes]
    change (incidenceCodes z.1 (marking p z) K).sort.idxOf (code (E x).val) = _
    rw [hcKey, canonical_rank]
  have hlabels : (V.inventory a).map (V.canonical a).toEmbedding = L.labels := by
    rw [V.canonical_labels]
    change Finset.range I.card = Finset.range (incidenceCodes z.1 (marking p z) K).card
    rw [← hcodes, Finset.card_image_of_injOn hInj]
  have hdir (i : ℕ) (hi : i ∈ L.labels) :
      V.direction a ((V.canonical a).symm i) = L.direction i := by
    let x := L.incidence ⟨i, hi⟩
    have hh : (V.canonical a).symm i = (E x).val := by
      apply (V.canonical a).injective
      rw [Equiv.apply_symm_apply, hcanon]
      exact (congrArg Subtype.val (L.incidence.symm_apply_apply ⟨i, hi⟩)).symm
    rw [hh]
    change namedIncidenceDirection a (physicalIncidenceLabel H x) = _
    rw [physicalIncidenceDirection H a hK, LabelledIncidences.direction, dite_eq_left hi]
  have hj : V.canonical a (physicalIncidenceLabel H j) ∈ L.labels :=
    hcanon j ▸ (L.incidence.symm j).property
  refine (V.readColour_mem_iff_fixedAt W H hc hr a K hK _ hlabels hdir hj).trans ?_
  have he : (⟨V.canonical a (physicalIncidenceLabel H j), hj⟩ : L.labels) = L.incidence.symm j :=
    Subtype.ext (hcanon j)
  rw [he, Equiv.apply_symm_apply]

private theorem readColour_subset {r : Reading C d} (V : ReadingSeedView p r)
    (W : BudWeights p d) (a : C.inside) (seeds : Name × Name) :
    V.readColour W a seeds ⊆ V.inventory a := by
  intro j hj
  unfold ReadingSeedView.readColour at hj
  obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hj
  let I := (V.inventory a).map (V.canonical a).toEmbedding
  let law := W.fixedSubsetLaw I (V.direction a ∘ (V.canonical a).symm)
  let drawn := atomSampler law.toMeasure (emptyChoice I) seeds
  change u ∈ drawn.val at hu
  have hsmall := (Finset.mem_powerset.mp drawn.property) hu
  obtain ⟨l, hl, h⟩ := Finset.mem_map.mp hsmall
  change (V.canonical a) l = u at h
  change (V.canonical a).symm u = j at he
  have eq : l = j := ((V.canonical a).symm_apply_eq.mpr h.symm).symm.trans he
  exact eq ▸ hl

private theorem fixedBond_not_boundary (W : BudWeights p d) {A B : Finset ℕ}
    (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B)
    {x y : Particle z.1.1} (hxy : ParticleAdj x y)
    (hne : particleColony (p := p) y ≠ particleColony (p := p) x)
    (hfixed : Incidence.edge x y hxy rfl hne ∈ fixedAt W z (particleColony (p := p) x)) :
    Nat.pair (min (H.colonySlot (particleColony (p := p) x)) (H.colonySlot (particleColony (p := p) y)))
      (max (H.colonySlot (particleColony (p := p) x)) (H.colonySlot (particleColony (p := p) y))) ∉ B := by
  intro hb
  let K := particleColony (p := p) x
  let K' := particleColony (p := p) y
  let a := H.colonySlot K
  let b := H.colonySlot K'
  let j := Nat.pair (min a b) (max a b)
  change j ∈ B at hb
  have hcomponents : PublicData.componentCode (observe z W) a = PublicData.componentCode (observe z W) b :=
    (H.components_iff W K K').mpr (.single ⟨⟨x, y, hxy, hne.symm⟩, Or.inl hfixed, rfl⟩)
  obtain ⟨hn, hsort, hadj, ha, hb'⟩ := (boundaryPrivate% crossing_data) W hv hB hb
  change j.unpair.1 < j.unpair.2 at hsort
  change (lattice d).Adj (PublicData.slot d j.unpair.1).1 (PublicData.slot d j.unpair.2).1 at hadj
  change PublicData.present (observe z W) j.unpair.1 at ha
  change PublicData.present (observe z W) j.unpair.2 at hb'
  have he := PublicData.endpoints_pair hsort hadj ha hb'
  rw [Nat.pair_unpair] at he
  apply hn
  rw [he]
  rcases le_total a b with h | h
  · simpa only [j, min_eq_left h, max_eq_right h, Nat.unpair_pair] using hcomponents
  · simpa only [j, min_eq_right h, max_eq_left h, Nat.unpair_pair] using hcomponents.symm

private def decodedGluingIndex (W : BudWeights p d) {r : Reading C d} (V : ReadingSeedView p r)
    (z : MarkedSample d) : GluingIndex C :=
  (readingRoot r, fun a ↦ V.readColour W a
    ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a)))

include H in
/-- The finite prefix decodes a root and a retained subset on the common
forest. An incidence of an edge crossing the public boundary is free. -/
private theorem decodedGluingIndex_shared (W : BudWeights p d) {A B : Finset ℕ}
    (hv : PublicData.viable (observe z W)) (hB : (gamma W).boundary z A = B)
    (hc : z ∈ selected W B C) {r : Reading C d} (hr : z ∈ readingEvent (p := p) C r)
    (hCore : ∀ a, ∃ u, IsReadingCore p r a u)
    {g : ℕ} (hg : g ∈ B) (ht : readingTree C r = insert g F) :
    decodedGluingIndex W (readingSeedDecoder r hCore) z ∈ sharedGluingIndices C F := by
  let V := readingSeedDecoder r hCore
  intro a j hj
  let seeds := ((r.1.record z).1.1 (V.core a), (r.1.record z).1.2.1 (V.core a))
  change j ∈ V.readColour W a seeds at hj
  have hInv : j ∈ readingInventory r a := readColour_subset V W a seeds hj
  apply (gluingPrivate% mem_slotInventory).mpr
  rcases (gluingPrivate% mem_slotInventory).mp hInv with ⟨b, hab, hlabel⟩ | h | h
  · have hnot : slotBondLabel a b ∉ B := by
      obtain ⟨K, hK⟩ := (H.present_iff W a.val).mp (hc.1.2.2.1 a.val a.property)
      obtain ⟨i, hi⟩ := physicalIncidenceLabel_surj H W hc hr a hK hInv
      have hfix := (decodedColour_iff H W hc hr hCore a hK i).mp (hi.symm ▸ hj)
      cases i with
      | formalRoot _ => exact (Nat.succ_ne_zero _ (hlabel.trans hi.symm)).elim
      | edge x y hxy hx hy =>
        subst K
        have ha : H.colonySlot (particleColony (p := p) x) = a.val := hK
        have hb : H.colonySlot (particleColony (p := p) y) = b.val :=
          Nat.succ.inj (hi.trans hlabel.symm)
        have hn := fixedBond_not_boundary H W hv hB hxy hy hfix
        simpa only [ha, hb, slotBondLabel] using hn
    obtain he | hf := Finset.mem_insert.mp (ht ▸ hab.2)
    · exact (hnot (he.symm ▸ hg)).elim
    · exact Or.inl ⟨b, ⟨hab.1, hf⟩, hlabel⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Physical

private theorem sameColony_sameSlot {z : MarkedSample d} {x y : Particle z.1.1}
    {a b : ℕ} (hx : endQuery p z x.val (PublicData.slot d a))
    (hy : endQuery p z y.val (PublicData.slot d b))
    (he : particleColony (p := p) x = particleColony (p := p) y) : a = b := by
  obtain ⟨hax, hna⟩ := (endQuery_iff p z x _).mp hx
  obtain ⟨hby, hnb⟩ := (endQuery_iff p z y _).mp hy
  change colonyOf 0 z.1 (marking p z) x = colonyOf 0 z.1 (marking p z) y at he
  have hs : (PublicData.slot d a).1 = (PublicData.slot d b).1 := by
    rw [he] at hax
    exact hax.symm.trans hby
  rw [← hs, ← he] at hnb
  apply (PublicData.slot d).injective
  refine Prod.ext hs ?_
  let T := namesAtSite p z (PublicData.slot d a).1
  have hT : T.Finite := by
    by_contra hn
    have hpad : rankedName p z (PublicData.slot d a).1 (PublicData.slot d a).2 = .inl () :=
      dite_eq_right hn
    rw [hpad] at hna
    contradiction
  unfold rankedName at hna hnb
  rw [dite_eq_left hT] at hna hnb
  split at hna
  · split at hnb
    · exact congrArg Fin.val ((hT.toFinset.orderIsoOfFin rfl).injective
        (Subtype.ext (Sum.inr.inj (hna.trans hnb.symm))))
    · contradiction
  · contradiction

private theorem passingReading_far_core (W : BudWeights p d) {A B : Finset ℕ}
    {s : Set (PublicData d)} {r : Reading C d} {z : MarkedSample d}
    (hz : z ∈ passingReading W A B s r) : ¬rawBud p z r.1.tree.exitWord := by
  have hr := hz.2.2
  have hc := hz.2.1.2
  let t := r.1.tree
  have hg := ((r.1.mem_event z).mp hr.1).1
  let x : Particle z.1.1 := ⟨t.exitWord.dropLast, exit_parent_mem t hg⟩
  let y : Particle z.1.1 := ⟨t.exitWord, hg.1 ▸ spine_mem_kestenTree _ _⟩
  have ha : ParticleAdj y x := exit_parent_step t
  have hne : particleColony (p := p) x ≠ particleColony (p := p) y := by
    intro h
    have he := sameColony_sameSlot hr.2.1 hr.2.2.1 h
    exact hc.1.2.2.2.2.1 (he ▸ hc.1.2.2.2.1)
  exact fun hb ↦ (Incidence.edge y x ha rfl hne).carrier_isCore 0 z.1 (marking p z)
    ((rawBud_iff p z y.val y.property).mp hb)

namespace PhysicalGluingSource

variable {W : BudWeights p d} {A B : Finset ℕ} (X : PhysicalGluingSource W A B C F e f)
  (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)

/-- The far endpoint remains a core when a passing reading is replayed
with its decoded continuation across the other completion. -/
theorem replay_farEndpoint_core (i : (X.reconstructionDiagrams he hf hF).index)
    (q q' : (X.reconstructionDiagrams he hf hF).SupportedReading i) {z z' : MarkedSample d}
    {s : Set (PublicData d)} (hz : z ∈ passingReading W A B s q.val.2)
    (hz' : z' ∈ (X.reconstructionDiagrams he hf hF).compatible W i q')
    (hx : (X.reconstructionDiagrams he hf hF).exteriorRecord i q z =
      (X.reconstructionDiagrams he hf hF).exteriorRecord i q' z') :
    ¬rawBud p z' q'.val.2.1.tree.exitWord :=
  fun h ↦ passingReading_far_core W hz
    ((X.farEndpoint_bud_iff he hf hF i q q' hz.2.2.1 hz'.1 hx).mpr h)

/-- Exterior particles retain their colony equivalence after replay.
The two ends of the outgoing edge remain cores. -/
theorem replay_continuation_sameClass (i : (X.reconstructionDiagrams he hf hF).index)
    (q q' : (X.reconstructionDiagrams he hf hF).SupportedReading i) {z z' : MarkedSample d}
    {s : Set (PublicData d)} (hz : z ∈ passingReading W A B s q.val.2)
    (hz' : z' ∈ (X.reconstructionDiagrams he hf hF).compatible W i q')
    (hx : (X.reconstructionDiagrams he hf hF).exteriorRecord i q z =
      (X.reconstructionDiagrams he hf hF).exteriorRecord i q' z') (u v : List ℕ) :
    sameClass p z (q.val.2.1.tree.exitWord ++ u) (q.val.2.1.tree.exitWord ++ v) ↔
      sameClass p z' (q'.val.2.1.tree.exitWord ++ u) (q'.val.2.1.tree.exitWord ++ v) := by
  have ht := (X.exteriorRecord_continuation he hf hF i q z).symm.trans
    ((congrArg Prod.snd hx).trans (X.exteriorRecord_continuation he hf hF i q' z'))
  exact continuation_sameClass_iff _ _ p ((q.val.2.1.mem_event z).mp hz.2.2.1).1
    ((q'.val.2.1.mem_event z').mp hz'.1).1 ht
    (X.supported_samples_exit_direction he hf hF i q q' hz.2.2.1 hz'.1)
    (X.supported_nearEndpoint_core he hf hF i q hz.2.2.1) (passingReading_far_core W hz)
    (X.supported_nearEndpoint_core he hf hF i q' hz'.1)
    (X.replay_farEndpoint_core he hf hF i q q' hz hz' hx) u v

end PhysicalGluingSource

def emptyRetainedIndex (o : C.inside) : sharedGluingIndices C F :=
  ⟨(o, fun _ ↦ ∅), fun _ ↦ Finset.empty_subset _⟩

private theorem sameRoot_support {W : BudWeights p d} {A B : Finset ℕ}
    (X : PhysicalGluingSource W A B C F e f) (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)
    {i i' : sharedGluingIndices C F} (h : i.val.1 = i'.val.1) (b : Bool) (r : Reading C d) :
    InCompletion (p := p) (X.diagram he hf hF i) b r ↔
      InCompletion (p := p) (X.diagram he hf hF i') b r := by
  obtain ⟨⟨o, J⟩, hJ⟩ := i
  obtain ⟨⟨o', J'⟩, hJ'⟩ := i'
  change o = o' at h
  subst o'
  rfl

/-- Plane-code recovery, with no retained labels or exterior test imposed.
It asks for an inverse to the forward assembly on a physical reading
of the prescribed rooted tree (paper lines 1777–1784). -/
def RecoversPhysicalPlaneCodes (W : BudWeights p d) {A B : Finset ℕ}
    (s : Set (PublicData d)) (X : PhysicalGluingSource W A B C F e f)
    (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B) : Prop :=
  ∀ b r, readingTree C r = insert (bif b then f else e) F →
    ∀ z, z ∈ physicalReading W A B s r → SampleNames p z → PublicData.viable (observe z W) →
      InCompletion (p := p) (X.diagram he hf hF (emptyRetainedIndex (readingRoot r))) b r

/-- Code recovery alone implies coverage. The retained root/forest key and
compatibility test are reconstructed from the physical reading's seeds. -/
theorem coversPhysicalReadings_of_planeCodes (W : BudWeights p d) {A B : Finset ℕ}
    (s : Set (PublicData d)) (X : PhysicalGluingSource W A B C F e f)
    (he : e ∈ B) (hf : f ∈ B) (hF : Disjoint F B)
    (hPlane : RecoversPhysicalPlaneCodes W s X he hf hF) :
    CoversPhysicalReadings W A B s (X.reconstructionDiagrams he hf hF) := by
  intro b r ht z hz H hv
  let D := X.reconstructionDiagrams he hf hF
  have hc := hz.1.2
  have hr := hz.2
  have hCore : ∀ a, ∃ u, IsReadingCore p r a u := exists_readingCore W H hc hr
  let V := readingSeedDecoder r hCore
  have hcross : (bif b then f else e) ∈ B := by cases b <;> assumption
  let i : D.index := ⟨decodedGluingIndex W V z,
    decodedGluingIndex_shared H W hv hz.1.1.2.2 hc hr hCore hcross ht⟩
  have hp := hPlane b r ht z hz H hv
  have hr' : InCompletion (p := p) (D.diagram i) b r :=
    (sameRoot_support X he hf hF (i := emptyRetainedIndex (readingRoot r)) (i' := i)
      rfl b r).mp hp
  let q : D.SupportedReading i := ⟨(b, r), hr'⟩
  have hview : D.view r = some V := dite_eq_left hCore
  have heq : D.supportedView i q = V := Option.some.inj ((D.view_eq_some i q).symm.trans hview)
  refine ⟨i, hr', hr.1, ?_⟩
  change r.1.record z ∈ (D.supportedView i q).test W i.val.1 i.val.2 Set.univ
  rw [heq]
  exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, Set.mem_univ _⟩

/-- The inverse assembly assertion for all physical strata in the
reconstruction statement. -/
def GluingPlaneRecovery (W : BudWeights p d) : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ) (he : e ∈ B) (hf : f ∈ B), e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ) (hF : Disjoint F B),
      ∀ X : PhysicalGluingSource W A B C F e f, RecoversPhysicalPlaneCodes W s X he hf hF

/-- The pointwise replay assertion for the decoder constructed here.
Its exterior is exactly the slot-indexed names and the continuation. -/
def GluingExteriorReplay (W : BudWeights p d) : Prop :=
  ∀ (A B : Finset ℕ) (e f : ℕ) (he : e ∈ B) (hf : f ∈ B), e < f →
    ∀ s : Set (PublicData d), PublicCylinder s → ∀ (C : NamedCut) (F : Finset ℕ) (hF : Disjoint F B),
      ∀ X : PhysicalGluingSource W A B C F e f,
        ReconnectionExteriorAgreement W A B s (X.reconstructionDiagrams he hf hF)

theorem gluingDiagramReconstruction_proved (W : BudWeights p d)
    (hPlane : GluingPlaneRecovery W) (hReplay : GluingExteriorReplay W) :
    GluingDiagramReconstruction W := by
  intro A B e f he hf hef s hs C F hF X
  exact ⟨X.reconstructionDecoder he hf hF,
    coversPhysicalReadings_of_planeCodes W s X he hf hF (hPlane A B e f he hf hef s hs C F hF X),
    hReplay A B e f he hf hef s hs C F hF X⟩

end BRW.Recurrence.NamedCut

#print axioms BRW.Recurrence.NamedCut.PhysicalGluingSource.reconstructionDecoder
#print axioms BRW.Recurrence.NamedCut.coversPhysicalReadings_of_planeCodes
#print axioms BRW.Recurrence.NamedCut.PhysicalGluingSource.farEndpoint_bud_iff
#print axioms BRW.Recurrence.NamedCut.PhysicalGluingSource.replay_farEndpoint_core
#print axioms BRW.Recurrence.NamedCut.PhysicalGluingSource.supported_nearEndpoint_core
#print axioms BRW.Recurrence.NamedCut.PhysicalGluingSource.replay_continuation_sameClass
#print axioms BRW.Recurrence.NamedCut.physicalReading_entry
#print axioms BRW.Recurrence.NamedCut.physicalReading_route_child
#print axioms BRW.Recurrence.NamedCut.physicalReading_localRows
#print axioms BRW.Recurrence.NamedCut.gluingDiagramReconstruction_proved
