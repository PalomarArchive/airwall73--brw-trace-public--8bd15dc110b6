module

public import BRW.EternalVisits
import all BRW.ProofCuttingIdentity

@[expose] public section

/-! Ancestor transport, §3.2 of the revised paper. A finite record is read
from the lower end upwards. Each move consumes one marked family and one
upward direction. It produces an ordinary family and a specified downward
edge at the new root. We compare restricted laws of the complete fields. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

section TwoMarks

variable {d : ℕ}

structure TwoPointedTree (d : ℕ) where
  tree : SpatialTree d
  first : tree.vertices
  second : tree.vertices

local instance : MeasurableSpace Address := ⊤

instance : MeasurableSpace (TwoPointedTree d) :=
  MeasurableSpace.comap (fun t ↦ (t.tree, t.first.val, t.second.val)) inferInstance

/-- A single spatial isomorphism carries both marks, in order. -/
def SameTwoRootedTree (s t : TwoPointedTree d) : Prop :=
  ∃ e : s.tree.vertices ≃ t.tree.vertices, e s.first = t.first ∧ e s.second = t.second ∧
    (∀ v, t.tree.site (e v) = s.tree.site v) ∧
    ∀ v w : s.tree.vertices, s.tree.graph.Adj v w ↔ t.tree.graph.Adj (e v) (e w)

theorem sameTwoRootedTree_equivalence : Equivalence (@SameTwoRootedTree d) := by
  constructor
  · exact fun s ↦ ⟨Equiv.refl _, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  · rintro s t ⟨e, h, k, hs, hg⟩
    refine ⟨e.symm, e.symm_apply_eq.mpr h.symm, e.symm_apply_eq.mpr k.symm, ?_, ?_⟩
    · intro v
      simpa using (hs (e.symm v)).symm
    · intro v w
      simpa using (hg (e.symm v) (e.symm w)).symm
  · rintro s t u ⟨e, h, k, hs, hg⟩ ⟨f, h', k', hs', hg'⟩
    exact ⟨e.trans f, (congrArg f h).trans h', (congrArg f k).trans k',
      fun v ↦ (hs' _).trans (hs v), fun v w ↦ (hg v w).trans (hg' _ _)⟩

/-- The quotient carries the quotient measurable space. -/
abbrev BiClass (d : ℕ) := Quot (@SameTwoRootedTree d)

def at2 (T : SpatialTree d) (a b : T.vertices) : BiClass d := Quot.mk _ ⟨T, a, b⟩

theorem measurable_biClass :
    Measurable (Quot.mk (@SameTwoRootedTree d)) := measurable_quot_mk

theorem measurable_at2 {Ω : Type*} [MeasurableSpace Ω] {T : Ω → SpatialTree d}
    (a b : ∀ t, (T t).vertices) (hT : Measurable T)
    (ha : Measurable fun t ↦ (a t).val) (hb : Measurable fun t ↦ (b t).val) :
    Measurable (fun t ↦ at2 (T t) (a t) (b t)) := by
  have hp : Measurable (fun t ↦ (⟨T t, a t, b t⟩ : TwoPointedTree d)) :=
    measurable_comap_iff.mpr (hT.prodMk (ha.prodMk hb))
  exact measurable_biClass.comp hp

def swap2 : BiClass d → BiClass d :=
  Quot.lift (fun s ↦ at2 s.tree s.second s.first) (by
    rintro s t ⟨e, h, k, hs, hg⟩
    exact Quot.sound ⟨e, k, h, hs, hg⟩)

@[simp] theorem swap2_at2 (T : SpatialTree d) (a b : T.vertices) :
    swap2 (at2 T a b) = at2 T b a := rfl

theorem swap2_involutive : Function.Involutive (swap2 (d := d)) := by
  rintro ⟨s⟩
  rfl

theorem measurable_swap2 : Measurable (swap2 (d := d)) := by
  have h : Measurable (fun t : TwoPointedTree d ↦ (t.tree, t.first.val, t.second.val)) :=
    comap_measurable _
  have hs : Measurable (fun t : TwoPointedTree d ↦
      (⟨t.tree, t.second, t.first⟩ : TwoPointedTree d)) :=
    measurable_comap_iff.mpr (h.fst.prodMk (h.snd.snd.prodMk h.snd.fst))
  exact fun _ hu ↦ (measurable_biClass.comp hs) hu

end TwoMarks

section Parents

private theorem drop_mem (c : OffspringField) (w : List ℕ) (h : w ∈ ordinaryTree c) :
    w.dropLast ∈ ordinaryTree c := by
  induction w using List.reverseRecOn with
  | nil => exact root_mem_ordinaryTree _
  | append_singleton v j _ => simpa using (child_mem_ordinaryTree _ _ _).mp h |>.1

theorem parent_mem_eternalVertices (ω : KestenSample) {a : Address}
    (h : a ∈ eternalVertices ω) : parent a ∈ eternalVertices ω := by
  rcases a with ⟨n, _ | ⟨j, w⟩⟩
  · trivial
  cases n with
  | zero => exact drop_mem (fun v ↦ ω.2 (0 :: v)) (j :: w) h
  | succ n =>
    cases w with
    | nil => trivial
    | cons k v =>
      exact ⟨h.1, h.2.1, drop_mem (fun u ↦ ω.2 ((n+1) :: j :: u)) (k :: v) h.2.2⟩

variable (x : Site starDim) (ω : SpatialSample starDim)

def parentVertex (v : (eternalTree x ω).vertices) : (eternalTree x ω).vertices :=
  ⟨parent v.val, parent_mem_eternalVertices ω.1 v.property⟩

def anc (i : ℕ) := (parentVertex x ω)^[i]

def desc (i : ℕ) (a : (eternalTree x ω).vertices) : Set (eternalTree x ω).vertices :=
  {u | anc x ω i u = a}

@[simp] theorem anc_zero (v : (eternalTree x ω).vertices) : anc x ω 0 v = v := rfl

theorem anc_succ (i : ℕ) (v : (eternalTree x ω).vertices) :
    anc x ω (i+1) v = parentVertex x ω (anc x ω i v) :=
  Function.iterate_succ_apply' _ _ _

theorem anc_val (i : ℕ) (v : (eternalTree x ω).vertices) :
    (anc x ω i v).val = parent^[i] v.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [anc_succ, Function.iterate_succ_apply']
    exact congrArg parent ih

@[simp] theorem anc_origin_val (i : ℕ) :
    (anc x ω i (originVertex x ω)).val = (i, []) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [anc_succ]
    exact congrArg parent ih

private theorem parent_append (n : ℕ) (w : List ℕ) (j : ℕ) :
    parent (n, w ++ [j]) = (n, w) := by
  cases w with
  | nil => rfl
  | cons k v =>
    change (n, ((k :: v) ++ [j]).dropLast) = _
    rw [List.dropLast_concat]

theorem iterate_parent_eq_origin (i n : ℕ) (w : List ℕ) :
    parent^[i] (n, w) = (0, []) ↔ n = 0 ∧ w.length = i := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    have he : parent^[i] (n, []) = (n+i, []) := by
      induction i with
      | zero => rfl
      | succ i hi => rw [Function.iterate_succ_apply', hi]; rfl
    simp [he, eq_comm]
  | append_singleton w j ih =>
    cases i with
    | zero => simp
    | succ i => rw [Function.iterate_succ_apply, parent_append, ih]; simp

theorem mem_desc_origin_iff (i : ℕ) (v : (eternalTree x ω).vertices) :
    v ∈ desc x ω i (originVertex x ω) ↔ v.val.1 = 0 ∧ v.val.2.length = i := by
  change anc x ω i v = originVertex x ω ↔ _
  rw [Subtype.ext_iff, anc_val]
  exact iterate_parent_eq_origin _ _ _

/-- An isomorphism retaining the parent direction, before forgetting order. -/
structure ParentIso (z : Site starDim) (η : SpatialSample starDim) where
  e : (eternalTree x ω).vertices ≃ (eternalTree z η).vertices
  site : ∀ v, (eternalTree z η).site (e v) = (eternalTree x ω).site v
  up : ∀ v, e (parentVertex x ω v) = parentVertex z η (e v)

variable {x ω} {z : Site starDim} {η : SpatialSample starDim}

theorem ParentIso.anc_eq (E : ParentIso x ω z η) (i : ℕ) (v : (eternalTree x ω).vertices) :
    E.e (anc x ω i v) = anc z η i (E.e v) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [anc_succ, anc_succ, E.up, ih]

theorem ParentIso.at2_eq (E : ParentIso x ω z η) (a b : (eternalTree x ω).vertices) :
    at2 (eternalTree x ω) a b = at2 (eternalTree z η) (E.e a) (E.e b) := by
  refine Quot.sound ⟨E.e, rfl, rfl, E.site, ?_⟩
  have adj (y : Site starDim) (s : SpatialSample starDim) (v w : (eternalTree y s).vertices) :
      (eternalTree y s).graph.Adj v w ↔
        v ≠ w ∧ (parentVertex y s v = w ∨ parentVertex y s w = v) := by
    simp only [Ne, Subtype.ext_iff]
    rfl
  intro v w
  rw [adj, adj, ← E.up, ← E.up]
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

end Parents


/-- The two descriptions of a specified child agree even at zero-mass sizes.
There is no marked family of size zero. -/
theorem marked_child_weight (p : CriticalOffspring) (m : MarkedFamily) :
    p.sizeBiased m.1 / (m.1 : ℝ≥0∞) = p.markedLaw m ∧ p.markedLaw m = p.μ m.1 := by
  refine ⟨?_, rfl⟩
  change (m.1 : ℝ≥0∞) * p.μ m.1 / m.1 = p.μ m.1
  have h : m.1 ≠ 0 := (Nat.zero_lt_of_lt m.2.isLt).ne'
  rw [div_eq_mul_inv, mul_comm _ (p.μ m.1), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h) (ENNReal.natCast_ne_top _), mul_one]

namespace AncestorPath

abbrev Edge := MarkedFamily × Dir starDim

def back (a : Dir starDim) : Dir starDim := (a.1, !a.2)

theorem back_vec (a : Dir starDim) : dirVec (back a) = -dirVec a := by
  obtain ⟨i, b⟩ := a
  cases b <;> simp [back, dirVec_neg]

theorem back_back (a : Dir starDim) : back (back a) = a := by simp [back]

theorem back_mass (a : Dir starDim) : stepLaw starDim {back a} = stepLaw starDim {a} := by
  rw [stepLaw_singleton, stepLaw_singleton]

/-- Pull back an address at the new root to the old presentation. -/
def lower (j : ℕ) : Address → Address
  | (0, []) => (1, [])
  | (0, b :: w) => if b = j then (0, w) else (1, b :: w)
  | (n+1, w) => (n+2, w)

private def higher (j : ℕ) : Address → Address
  | (0, w) => (0, j :: w)
  | (n+1, w) => (n, w)

private theorem higher_lower (j : ℕ) : Function.LeftInverse (higher j) (lower j) := by
  rintro ⟨_ | n, w⟩
  · cases w with
    | nil => rfl
    | cons b w => by_cases hb : b = j <;> simp [lower, higher, hb]
  · rfl

def readWord (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: w => (lower j (n,w)).1 :: (lower j (n,w)).2

private theorem readWord_inj (j : ℕ) : Function.Injective (readWord j) := by
  rintro (_ | ⟨n, w⟩) (_ | ⟨m, v⟩) h <;> simp only [readWord, List.cons.injEq] at h
  · rfl
  · contradiction
  · contradiction
  have he : (n,w) = (m,v) := (higher_lower j).injective (Prod.ext h.1 h.2)
  cases he
  rfl

/-- The unused step at [0] is read from [0], freeing [1] for the reversed edge. -/
def readStep (j : ℕ) : List ℕ → List ℕ :=
  Equiv.swap [0] [1] ∘ readWord j

private theorem readStep_inj (j : ℕ) : Function.Injective (readStep j) :=
  (Equiv.swap [0] [1]).injective.comp (readWord_inj j)

private theorem readStep_child (j : ℕ) : readStep j [0,j] = [1] := by
  simp [readStep, readWord, lower]

section Fields
open private restrict_field_map from BRW.ProofCuttingIdentity
open BranchingProcess

variable {I A : Type} [MeasurableSpace A] [DecidableEq I]

def pin (r : I → I) (i : I) (a : A) (f : I → A) (w : I) :=
  if w = i then a else f (r w)

private theorem measurable_pin (r : I → I) (i : I) (a : A) : Measurable (pin r i a) := by
  apply Measurable.of_eval
  intro w
  by_cases h : w = i
  · simp only [pin, h, ite_true]; exact measurable_const
  · simp only [pin, h, ite_false]; exact measurable_pi_apply _

variable [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]

private def fill (i : I) (a : A) (u : {w : I // w ≠ i} → A) (w : I) : A :=
  if h : w = i then a else u ⟨w,h⟩

omit [MeasurableSingletonClass A] in
private theorem measurable_fill (i : I) (a : A) : Measurable (fill i a) := by
  apply Measurable.of_eval
  intro w
  by_cases h : w = i
  · simp only [fill, h, dite_true]; exact measurable_const
  · simp only [fill, h, dite_false]; exact measurable_pi_apply _

/-- Reassemble a coordinate and its independent complement. No division by
the mass of the coordinate is required. -/
private theorem restrict_eq_fill (i : I) (a : A) :
    (fieldMeasure μ).restrict {f : I → A | f i = a} =
      μ {a} • (fieldMeasure μ).map (fill i a) := by
  let r : {w : I // w ≠ i} → I := Subtype.val
  have hr := restrict_field_map μ i {a} (measurableSet_singleton _) r
    Subtype.val_injective (fun w ↦ w.property)
  rw [← Measure.map_smul _ (measurable_fill _ _).aemeasurable, ← hr, Measure.map_map (measurable_fill _ _)
    (show Measurable (fun (x : I → A) b ↦ x (r b)) from
      Measurable.of_eval fun b ↦ measurable_pi_apply (r b))]
  refine (Measure.map_id (μ := (fieldMeasure μ).restrict {f : I → A | f i = a})).symm.trans
    (Measure.map_congr ?_)
  have hm : MeasurableSet {f : I → A | f i = a} :=
    (measurableSet_singleton a).preimage (measurable_pi_apply (X := fun _ : I ↦ A) i)
  filter_upwards [ae_restrict_mem hm] with f hf
  change f i = a at hf
  funext w
  by_cases h : w = i
  · simp [fill, h, hf]
  · simp [fill, h, r]

private theorem pin_law (r : I → I) (hr : Function.Injective r) (i : I) (a : A) :
    μ {a} • (fieldMeasure μ).map (pin r i a) =
      (fieldMeasure μ).restrict {f | f i = a} := by
  let s := fun w : {w : I // w ≠ i} ↦ r w.val
  let g := fun (f : I → A) w ↦ f (s w)
  have hg : (fieldMeasure μ).map g = fieldMeasure μ :=
    Measure.map_infinitePi_infinitePi_of_inj (hr.comp Subtype.val_injective)
  have he : pin r i a = fill i a ∘ g := by
    funext f w
    by_cases h : w = i <;> simp [pin, fill, g, s, h]
  rw [restrict_eq_fill, he, ← Measure.map_map (measurable_fill _ _)
    (show Measurable g from Measurable.of_eval fun _ ↦ measurable_pi_apply _), hg]

private theorem pin_restrict_law (r : I → I) (hr : Function.Injective r)
    (i : I) (a b : A) (hab : μ {a} = μ {b}) :
    ((fieldMeasure μ).restrict {f | f (r i) = a}).map (pin r i b) =
      (fieldMeasure μ).restrict {f | f i = b} := by
  let s := fun w : {w : I // w ≠ i} ↦ r w.val
  let g := fun (f : I → A) w ↦ f (s w)
  have hg : ((fieldMeasure μ).restrict {f | f (r i) = a}).map g = μ {a} • fieldMeasure μ :=
    restrict_field_map μ (r i) {a} (measurableSet_singleton _) s (hr.comp Subtype.val_injective)
      (fun w h ↦ w.property (hr h))
  have he : pin r i b = fill i b ∘ g := by
    funext f w
    by_cases h : w = i <;> simp [pin, fill, g, s, h]
  rw [restrict_eq_fill μ i b, he, ← Measure.map_map (measurable_fill _ _)
    (show Measurable g from Measurable.of_eval fun _ ↦ measurable_pi_apply _),
    hg, hab, Measure.map_smul _ (measurable_fill _ _).aemeasurable]

end Fields

/-- A record gives the size, the child pointing down to the old root, and the
step pointing up. Only the two coordinates determined by the record are set. -/
def rise (q : Edge) : SpatialSample starDim → SpatialSample starDim :=
  Prod.map (Prod.map (fun m n ↦ m (n+1)) (pin (readWord q.1.2.val) [0] q.1.1))
    (pin (readStep q.1.2.val) [0,q.1.2.val] (back q.2))

private theorem measurable_tail :
    Measurable (fun (m : ℕ → MarkedFamily) n ↦ m (n+1)) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

theorem measurable_rise (q : Edge) : Measurable (rise q) :=
  (measurable_tail.prodMap (measurable_pin _ _ _)).prodMap (measurable_pin _ _ _)

def above (q : Edge) : Set (SpatialSample starDim) :=
  {ω | ω.1.1 0 = q.1 ∧ ω.2 [1] = q.2}

def below (w : List ℕ) (q : Edge) : Set (SpatialSample starDim) :=
  {ω | ω.1.2 (0 :: w) = q.1.1 ∧ ω.2 (0 :: (w ++ [q.1.2.val])) = back q.2}

private theorem measurable_above (q : Edge) : MeasurableSet (above q) :=
  (measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst))
    measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply [1]).comp measurable_snd) measurable_const)

private theorem measurable_below (w : List ℕ) (q : Edge) : MeasurableSet (below w q) :=
  (measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
    measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const)

open private restrict_field_map from BRW.ProofCuttingIdentity in
theorem rise_law (p : CriticalOffspring) (q : Edge) :
    ((spatialLaw p starDim).restrict (above q)).map (rise q) =
      (spatialLaw p starDim).restrict (below [] q) := by
  let M := BranchingProcess.fieldMeasure (ι := ℕ) p.markedLaw.toMeasure
  let j := q.1.2.val
  let A := {m : ℕ → MarkedFamily | m 0 = q.1}
  let B := {c : OffspringField | c [0] = q.1.1}
  let C := {δ : StepField starDim | δ [1] = q.2}
  let D := {δ : StepField starDim | δ [0,j] = back q.2}
  have ha : (M.restrict A).map (fun m n ↦ m (n+1)) = p.μ q.1.1 • M := by
    have h := restrict_field_map p.markedLaw.toMeasure 0 {q.1} (measurableSet_singleton _)
      Nat.succ Nat.succ_injective (fun _ ↦ Nat.succ_ne_zero _)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      (marked_child_weight p q.1).2] at h
    exact h
  have hb : p.μ q.1.1 • (ordinaryLaw p).map (pin (readWord j) [0] q.1.1) =
      (ordinaryLaw p).restrict B := by
    have h := pin_law p.μ.toMeasure _ (readWord_inj j) [0] q.1.1
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
    exact h
  have hd : ((edgeStepLaw starDim).restrict C).map (pin (readStep j) [0,j] (back q.2)) =
      (edgeStepLaw starDim).restrict D := by
    have h := pin_restrict_law (stepLaw starDim) _ (readStep_inj j) [0,j] _ _ (back_mass q.2).symm
    rw [readStep_child] at h
    exact h
  have hl : above q = (A ×ˢ Set.univ) ×ˢ C := by ext; simp [above, A, C]
  have hr : below [] q = (Set.univ ×ˢ B) ×ˢ D := by ext; simp [below, B, D, j]
  rw [hl, hr, spatialLaw, kestenLaw, ← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_univ,
    rise, ← Measure.map_prod_map _ _ (measurable_tail.prodMap (measurable_pin _ _ _))
      (measurable_pin _ _ _), ← Measure.map_prod_map _ _ measurable_tail (measurable_pin _ _ _)]
  rw [ha, hd, Measure.prod_smul_left, ← Measure.prod_smul_right, hb]


section Geometry

variable (q : Edge) (ω : SpatialSample starDim)

private theorem rise_count (w : List ℕ) :
    (rise q ω).1.2 (0 :: q.1.2.val :: w) = ω.1.2 (0 :: w) := by
  simp [rise, pin, readWord, lower]

private theorem rise_down : (rise q ω).2 [0, q.1.2.val] = back q.2 := by
  simp [rise, pin]

private theorem rise_branch (w : List ℕ) (hw : w ≠ []) :
    (rise q ω).2 (0 :: q.1.2.val :: w) = ω.2 (0 :: w) := by
  simp [rise, pin, hw, readStep, readWord, lower, Equiv.swap_apply_of_ne_of_ne]

private theorem rise_side (b : ℕ) (hb : b ≠ q.1.2.val) (w : List ℕ) :
    (rise q ω).1.2 (0 :: b :: w) = ω.1.2 (1 :: b :: w) ∧
    (rise q ω).2 (0 :: b :: w) = ω.2 (1 :: b :: w) := by
  simp [rise, pin, hb, readStep, readWord, lower, Equiv.swap_apply_of_ne_of_ne]

private theorem rise_high (n : ℕ) (w : List ℕ) :
    (rise q ω).1.2 ((n+1) :: w) = ω.1.2 ((n+2) :: w) ∧
    (rise q ω).2 ((n+1) :: w) = ω.2 ((n+2) :: w) := by
  simp [rise, pin, readStep, readWord, lower, Equiv.swap_apply_of_ne_of_ne]

private theorem mem_cons (c : OffspringField) (j : ℕ) (w : List ℕ) :
    j :: w ∈ ordinaryTree c ↔ j < c [] ∧ w ∈ ordinaryTree (fun u ↦ c (j :: u)) := by
  induction w using List.reverseRecOn with
  | nil => simpa using child_mem_ordinaryTree c [] j
  | append_singleton w k ih =>
    change (j :: w) ++ [k] ∈ ordinaryTree c ↔ _
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih, and_assoc]

private theorem rise_mem (h : ω ∈ above q) (a : Address) :
    a ∈ eternalVertices (rise q ω).1 ↔ lower q.1.2.val a ∈ eternalVertices ω.1 := by
  rcases a with ⟨_ | n, w⟩
  · change w ∈ ordinaryTree (fun v ↦ (rise q ω).1.2 (0 :: v)) ↔ _
    cases w with
    | nil => exact iff_of_true (root_mem_ordinaryTree _) trivial
    | cons b w =>
      rw [mem_cons]
      have h0 : (rise q ω).1.2 [0] = q.1.1 := by simp [rise, pin]
      rw [h0, lower]
      by_cases hb : b = q.1.2.val
      · subst b
        simp only [ite_true, rise_count, q.1.2.isLt, true_and]
        rfl
      · rw [ite_eq_right hb]
        change _ ↔ b < (ω.1.1 0).1 ∧ b ≠ (ω.1.1 0).2.val ∧
          w ∈ ordinaryTree (fun v ↦ ω.1.2 (1 :: b :: v))
        rw [show ω.1.1 0 = q.1 from h.1]
        simp only [hb, ne_eq, not_false_eq_true, true_and, (rise_side q ω b hb _).1]
  · cases w with
    | nil => exact Iff.rfl
    | cons b w =>
      change b < (ω.1.1 (n+1)).1 ∧ b ≠ (ω.1.1 (n+1)).2.val ∧
        w ∈ ordinaryTree (fun v ↦ (rise q ω).1.2 ((n+1) :: b :: v)) ↔ _
      simp only [(rise_high q ω n _).1]
      rfl

private theorem lower_higher (h : ω ∈ above q) (a : Address) (ha : a ∈ eternalVertices ω.1) :
    lower q.1.2.val (higher q.1.2.val a) = a := by
  rcases a with ⟨_ | _ | n, w⟩
  · simp [higher, lower]
  · cases w with
    | nil => rfl
    | cons b w =>
      have hb : b ≠ q.1.2.val := h.1 ▸ (show b ≠ (ω.1.1 0).2.val from ha.2.1)
      simp [higher, lower, hb]
  · rfl

private theorem lower_parent (j : ℕ) (a : Address) :
    lower j (parent a) = parent (lower j a) := by
  rcases a with ⟨_ | n, _ | ⟨b, w⟩⟩
  · rfl
  · cases w with
    | nil => by_cases h : b = j <;> simp [lower, parent, h]
    | cons k w =>
      change lower j (0, b :: (k :: w).dropLast) = _
      by_cases h : b = j
      · simp only [lower, ite_eq_left h, parent]
      · simp only [lower, ite_eq_right h]; rfl
  · rfl
  · rfl

private theorem position_branch (x : Site starDim) (δ : StepField starDim) (j : ℕ) (w : List ℕ)
    (δ' : StepField starDim) (h : ∀ v, v ≠ [] → δ (j :: v) = δ' v) :
    position x δ (j :: w) = position (x + dirVec (δ [j])) δ' w := by
  induction w using List.reverseRecOn with
  | nil =>
    change position x δ ([] ++ [j]) = _
    rw [position_child, position_nil, position_nil]
    rfl
  | append_singleton w k ih =>
    change position x δ ((j :: w) ++ [k]) = _
    rw [position_child, position_child, ih, List.cons_append, h (w ++ [k]) (by simp)]

variable (x : Site starDim)

private theorem rise_ancestor (h : ω ∈ above q) (n : ℕ) :
    ancestorSite (rise q ω).2 (x + dirVec q.2) n = ancestorSite ω.2 x (n+1) := by
  induction n with
  | zero => simp [ancestorSite, h.2]
  | succ n ih =>
    rw [ancestorSite, ih, (rise_high q ω n []).2]
    rfl

private theorem rise_site (h : ω ∈ above q) (a : Address) :
    (eternalTree (x + dirVec q.2) (rise q ω)).site a =
      (eternalTree x ω).site (lower q.1.2.val a) := by
  rcases a with ⟨_ | n, w⟩
  · cases w with
    | nil =>
      simp only [eternalTree, lower, position_nil]
      exact rise_ancestor q ω x h 0
    | cons b w =>
      change position (x + dirVec q.2) (fun v ↦ (rise q ω).2 (0 :: v)) (b :: w) = _
      rw [lower]
      by_cases hb : b = q.1.2.val
      · subst b
        rw [ite_eq_left rfl, position_branch _ _ _ _ _ (rise_branch q ω)]
        simp only [rise_down, back_vec, add_neg_cancel_right]
        rfl
      · rw [ite_eq_right hb, position_branch _ _ _ _ (fun v ↦ ω.2 (1 :: b :: v))
            (fun v _ ↦ (rise_side q ω b hb v).2)]
        change _ = position (ancestorSite ω.2 x 1) (fun v ↦ ω.2 (1 :: v)) (b :: w)
        rw [position_branch _ _ _ _ (fun v ↦ ω.2 (1 :: b :: v)) (fun _ _ ↦ rfl),
          (rise_side q ω b hb []).2, ancestorSite, h.2]
        rfl
  · change position (ancestorSite (rise q ω).2 _ (n+1))
      (fun v ↦ (rise q ω).2 ((n+1) :: v)) w = _
    rw [rise_ancestor q ω x h]
    simp only [(rise_high q ω n _).2]
    rfl

private def riseEquiv (h : ω ∈ above q) :
    (eternalTree x ω).vertices ≃ (eternalTree (x + dirVec q.2) (rise q ω)).vertices where
  toFun v := ⟨higher q.1.2.val v.val, (rise_mem q ω h _).mpr
    ((lower_higher q ω h _ v.property).symm ▸ v.property)⟩
  invFun v := ⟨lower q.1.2.val v.val, (rise_mem q ω h _).mp v.property⟩
  left_inv v := Subtype.ext (lower_higher q ω h _ v.property)
  right_inv _ := Subtype.ext (higher_lower _ _)

private def riseIso (h : ω ∈ above q) :
    ParentIso x ω (x + dirVec q.2) (rise q ω) where
  e := riseEquiv q ω x h
  site v := by
    rw [rise_site q ω x h]
    exact congrArg (eternalTree x ω).site (lower_higher q ω h _ v.property)
  up v := by
    apply Subtype.ext
    apply (higher_lower q.1.2.val).injective
    change lower _ (higher _ (parent v.val)) = lower _ (parent (higher _ v.val))
    rw [lower_higher q ω h _ (parent_mem_eternalVertices _ v.property),
      lower_parent, lower_higher q ω h _ v.property]

end Geometry


/-! ### Finite paths

The list starts at the bottom. The word in the new ordinary tree is thus
assembled by appending the label of the first edge to the remaining word.
The last downward direction is the negative of the first upward one. -/

def word : List Edge → List ℕ
  | [] => []
  | q :: l => word l ++ [q.1.2.val]

@[simp] theorem word_length (l : List Edge) : (word l).length = l.length := by
  induction l <;> simp_all [word]

def top : List Edge → Site starDim → Site starDim
  | [], x => x
  | q :: l, x => top l (x + dirVec q.2)

theorem top_eq (l : List Edge) (x : Site starDim) :
    top l x = x + (l.map (fun q ↦ dirVec q.2)).sum := by
  induction l generalizing x with
  | nil => simp [top]
  | cons q l ih => simp [top, ih, add_assoc]

def climb : List Edge → SpatialSample starDim → SpatialSample starDim
  | [] => id
  | q :: l => climb l ∘ rise q

theorem measurable_climb (l : List Edge) : Measurable (climb l) := by
  induction l with
  | nil => exact measurable_id
  | cons q l ih => exact ih.comp (measurable_rise q)

def upCylinder : List Edge → Set (SpatialSample starDim)
  | [] => Set.univ
  | q :: l => rise q ⁻¹' upCylinder l ∩ above q

def downCylinder : List Edge → Set (SpatialSample starDim)
  | [] => Set.univ
  | q :: l => below (word l) q ∩ downCylinder l

theorem measurable_upCylinder (l : List Edge) : MeasurableSet (upCylinder l) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons q l ih => exact (ih.preimage (measurable_rise q)).inter (measurable_above q)

theorem measurable_downCylinder (l : List Edge) : MeasurableSet (downCylinder l) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons q l ih => exact (measurable_below _ q).inter ih

theorem upCylinder_iff (l : List Edge) (ω : SpatialSample starDim) :
    ω ∈ upCylinder l ↔ ∀ i : Fin l.length, (ω.1.1 i, ω.2 [i.val+1]) = l[i] := by
  induction l generalizing ω with
  | nil => simp [upCylinder]
  | cons q l ih =>
    change rise q ω ∈ upCylinder l ∧ ω ∈ above q ↔ _
    rw [ih]
    constructor
    · rintro ⟨ht, hh⟩ i
      cases i using Fin.cases with
      | zero => exact Prod.ext hh.1 hh.2
      | succ i =>
        have hi := ht i
        rw [(rise_high q ω i []).2] at hi
        exact hi
    · intro h
      refine ⟨fun i ↦ ?_, Prod.mk.inj (h 0)⟩
      rw [(rise_high q ω i []).2]
      exact h i.succ

private theorem climb_count (l : List Edge) (ω : SpatialSample starDim) (w : List ℕ) :
    (climb l ω).1.2 (0 :: (word l ++ w)) = ω.1.2 (0 :: w) := by
  induction l generalizing ω w with
  | nil => rfl
  | cons q l ih =>
    rw [climb, Function.comp_apply, word, List.append_assoc, ih]
    exact rise_count q ω w

private theorem climb_direction (l : List Edge) (ω : SpatialSample starDim)
    (w : List ℕ) (hw : w ≠ []) :
    (climb l ω).2 (0 :: (word l ++ w)) = ω.2 (0 :: w) := by
  induction l generalizing ω w with
  | nil => rfl
  | cons q l ih =>
    rw [climb, Function.comp_apply, word, List.append_assoc, ih _ _ (by simp)]
    exact rise_branch q ω w hw

private theorem preimage_below (l : List Edge) (q : Edge) :
    climb l ⁻¹' below (word l) q = below [] q := by
  ext ω
  have h := climb_count l ω []
  rw [List.append_nil] at h
  simp only [Set.mem_preimage, below, Set.mem_ofPred_eq, h, climb_direction l ω [_] (by simp)]
  rfl

/-- Equality on the full field sigma algebra, including all off-path
coordinates. The base case is the identity on the entire sample space. -/
theorem cylinder_map (p : CriticalOffspring) (l : List Edge) :
    ((spatialLaw p starDim).restrict (upCylinder l)).map (climb l) =
      (spatialLaw p starDim).restrict (downCylinder l) := by
  induction l with
  | nil => exact Measure.map_id
  | cons q l ih =>
    rw [upCylinder, climb, downCylinder,
      ← Measure.restrict_restrict ((measurable_upCylinder l).preimage (measurable_rise q)),
      ← Measure.map_map (measurable_climb l) (measurable_rise q),
      ← Measure.restrict_map (measurable_rise q) (measurable_upCylinder l), rise_law,
      Measure.restrict_restrict (measurable_upCylinder l), Set.inter_comm,
      ← preimage_below l q, ← Measure.restrict_restrict
        ((measurable_below _ q).preimage (measurable_climb l)),
      ← Measure.restrict_map (measurable_climb l) (measurable_below _ q), ih,
      Measure.restrict_restrict (measurable_below _ q)]

private theorem prescribed_mass {I J A : Type} [Fintype I] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : I → J) (hf : Function.Injective f) (a : I → A) :
    BranchingProcess.fieldMeasure μ {u : J → A | ∀ i, u (f i) = a i} = ∏ i, μ {a i} := by
  let E := Set.pi Set.univ (fun i ↦ ({a i} : Set A))
  have h : MeasurePreserving (fun u : J → A ↦ fun i ↦ u (f i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
    ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (f i)),
      Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have he : {u : J → A | ∀ i, u (f i) = a i} = (fun u i ↦ u (f i)) ⁻¹' E := by
    ext u
    simp [E]
  rw [he, h.measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (a i)).nullMeasurableSet]
  simp [BranchingProcess.fieldMeasure, Measure.infinitePi_eq_pi, Measure.pi_pi]

/-- The mass of either fully specified path, including the directions.
The product contains exactly one ordinary family factor per edge. -/
theorem cylinder_mass (p : CriticalOffspring) (l : List Edge) :
    spatialLaw p starDim (downCylinder l) = spatialLaw p starDim (upCylinder l) ∧
    spatialLaw p starDim (upCylinder l) =
      (∏ i : Fin l.length, p.μ l[i].1.1) * (2 * (starDim : ℝ≥0∞))⁻¹ ^ l.length := by
  constructor
  · have h := congrArg (fun μ : Measure (SpatialSample starDim) ↦ μ Set.univ) (cylinder_map p l)
    simpa only [Measure.map_apply (measurable_climb l) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using h.symm
  · let f := fun i : Fin l.length ↦ [i.val + 1]
    have hf : Function.Injective f := by
      intro i j h
      exact Fin.ext (by simpa [f] using h)
    have he : upCylinder l =
        ({m : ℕ → MarkedFamily | ∀ i : Fin l.length, m i = l[i].1} ×ˢ Set.univ) ×ˢ
        {δ : StepField starDim | ∀ i : Fin l.length, δ (f i) = l[i].2} := by
      ext ω
      simp only [upCylinder_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq,
        Prod.ext_iff, forall_and, f]
    rw [he, spatialLaw, kestenLaw, edgeStepLaw, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one,
      prescribed_mass p.markedLaw.toMeasure Fin.val Fin.val_injective (fun i ↦ l[i].1),
      prescribed_mass (stepLaw starDim) f hf (fun i ↦ l[i].2)]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      (marked_child_weight p _).2, stepLaw_singleton, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num

private theorem climb_branch_iso (l : List Edge) (x : Site starDim) (ω : SpatialSample starDim)
    (h : ω ∈ upCylinder l) :
    ∃ E : ParentIso x ω (top l x) (climb l ω),
      ∀ v : (eternalTree x ω).vertices, v.val.1 = 0 →
        (E.e v).val = (0, word l ++ v.val.2) := by
  induction l generalizing x ω with
  | nil =>
    refine ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨⟨n,w⟩, _⟩ (hn : n = 0)
    subst n
    rfl
  | cons q l ih =>
    let E := riseIso q ω x h.2
    obtain ⟨F, hF⟩ := ih (x + dirVec q.2) (rise q ω) h.1
    refine ⟨⟨E.e.trans F.e, fun v ↦ (F.site _).trans (E.site v),
      fun v ↦ (congrArg F.e (E.up v)).trans (F.up _)⟩, ?_⟩
    rintro ⟨⟨n,w⟩, hv⟩ (hn : n = 0)
    subst n
    let v : (eternalTree x ω).vertices := ⟨(0,w),hv⟩
    change (F.e (E.e v)).val = (0, word (q :: l) ++ w)
    rw [hF (E.e v) rfl, word, List.append_assoc]
    rfl

/-- Both marks, the full parent relation and every absolute site are kept. -/
theorem cylinder_iso (l : List Edge) (x : Site starDim) (ω : SpatialSample starDim)
    (h : ω ∈ upCylinder l) :
    ∃ E : ParentIso x ω (top l x) (climb l ω),
      E.e (anc x ω l.length (originVertex x ω)) = originVertex (top l x) (climb l ω) ∧
      (E.e (originVertex x ω)).val = (0, word l) := by
  obtain ⟨E, hE⟩ := climb_branch_iso l x ω h
  have hv := hE (originVertex x ω) rfl
  change _ = (0, word l ++ []) at hv
  rw [List.append_nil] at hv
  refine ⟨E, ?_, hv⟩
  rw [E.anc_eq]
  apply (mem_desc_origin_iff _ _ _ _).mpr
  simp [hv]


def upSteps (ω : SpatialSample starDim) (i : ℕ) : List (Dir starDim) :=
  List.ofFn fun n : Fin i ↦ ω.2 [n.val+1]

def downSteps (ω : SpatialSample starDim) (w : List ℕ) : List (Dir starDim) :=
  List.reverseRecOn (motive := fun _ ↦ List (Dir starDim)) w []
    (fun v j steps ↦ steps ++ [ω.2 (0 :: (v ++ [j]))])

def turn (s : List (Dir starDim)) : List (Dir starDim) := s.reverse.map back

theorem turn_turn (s : List (Dir starDim)) : turn (turn s) = s := by
  simp [turn, List.map_reverse, List.map_map, Function.comp_def, back_back]

theorem up_steps (l : List Edge) (ω : SpatialSample starDim) (h : ω ∈ upCylinder l) :
    upSteps ω l.length = l.map Prod.snd := by
  apply List.ext_getElem
  · simp [upSteps]
  · intro i hi _
    have hi' : i < l.length := by simpa [upSteps] using hi
    simpa [upSteps] using congrArg Prod.snd ((upCylinder_iff l ω).mp h ⟨i,hi'⟩)

theorem down_steps (l : List Edge) (ω : SpatialSample starDim) (h : ω ∈ downCylinder l) :
    downSteps ω (word l) = turn (l.map Prod.snd) := by
  induction l with
  | nil => simp [word, downSteps, turn]
  | cons q l ih =>
    have hs (w : List ℕ) (j : ℕ) :
        downSteps ω (w ++ [j]) = downSteps ω w ++ [ω.2 (0 :: (w ++ [j]))] := by
      simp [downSteps]
    rw [word, hs, ih h.2, h.1.2]
    simp [turn]

theorem down_word_mem (l : List Edge) (ω : SpatialSample starDim) (h : ω ∈ downCylinder l) :
    word l ∈ ordinaryTree (fun w ↦ ω.1.2 (0 :: w)) := by
  induction l with
  | nil => exact root_mem_ordinaryTree _
  | cons q l ih =>
    rw [word, child_mem_ordinaryTree]
    exact ⟨ih h.2, h.1.1.symm ▸ q.1.2.isLt⟩

theorem down_site (l : List Edge) (x : Site starDim) (ω : SpatialSample starDim)
    (h : ω ∈ downCylinder l) :
    (eternalTree (top l x) ω).site (0, word l) = x := by
  change position (top l x) (fun w ↦ ω.2 (0 :: w)) (word l) = x
  induction l generalizing x with
  | nil => exact position_nil _ _
  | cons q l ih =>
    rw [word, top, position_child, ih _ h.2, h.1.2, back_vec, add_neg_cancel_right]

theorem up_site (l : List Edge) (x : Site starDim) (ω : SpatialSample starDim)
    (h : ω ∈ upCylinder l) :
    (eternalTree x ω).site (l.length, []) = top l x := by
  obtain ⟨E, he, _⟩ := cylinder_iso l x ω h
  have hs := E.site (anc x ω l.length (originVertex x ω))
  rw [he, origin_site, anc_origin_val] at hs
  exact hs.symm

abbrev Record (i : ℕ) := {l : List Edge // l.length = i}

theorem unique_up (i : ℕ) (ω : SpatialSample starDim) : ∃! r : Record i, ω ∈ upCylinder r.val := by
  let l := List.ofFn fun n : Fin i ↦ (ω.1.1 n, ω.2 [n.val+1])
  refine ⟨⟨l, by simp [l]⟩, (upCylinder_iff l ω).mpr ?_, ?_⟩
  · intro j
    simp [l]
  · rintro ⟨s, hs⟩ h
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [l] using hs
    · intro j hj _
      simpa [l] using ((upCylinder_iff s ω).mp h ⟨j,hj⟩).symm

private theorem below_inj (ω : SpatialSample starDim) (w : List ℕ) {q t : Edge}
    (h : ω ∈ below w q) (k : ω ∈ below w t) (he : q.1.2.val = t.1.2.val) : q = t := by
  obtain ⟨⟨m,j⟩,a⟩ := q
  obtain ⟨⟨n,b⟩,c⟩ := t
  have hn : m = n := h.1.symm.trans k.1
  subst n
  have hj : j = b := Fin.ext he
  subst b
  have ha : back a = back c := h.2.symm.trans k.2
  rw [← back_back a, ha, back_back]

theorem down_inj (ω : SpatialSample starDim) {l s : List Edge}
    (h : ω ∈ downCylinder l) (k : ω ∈ downCylinder s) (he : word l = word s) : l = s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons => simp [word] at he
  | cons q l ih =>
    cases s with
    | nil => simp [word] at he
    | cons t s =>
      obtain ⟨hw, hj⟩ : word l = word s ∧ q.1.2.val = t.1.2.val := by simpa [word] using he
      have hl := ih h.2 k.2 hw
      subst s
      rw [below_inj ω _ h.1 k.1 hj]

theorem down_exists (ω : SpatialSample starDim) (w : List ℕ)
    (h : w ∈ ordinaryTree (fun v ↦ ω.1.2 (0 :: v))) :
    ∃ l : List Edge, ω ∈ downCylinder l ∧ word l = w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], Set.mem_univ _, rfl⟩
  | append_singleton w j ih =>
    obtain ⟨hw, hj⟩ := (child_mem_ordinaryTree _ w j).mp h
    obtain ⟨l, hl, rfl⟩ := ih hw
    let q : Edge := (⟨_, ⟨j,hj⟩⟩, back (ω.2 (0 :: (word l ++ [j]))))
    exact ⟨q :: l, ⟨⟨rfl, (back_back _).symm⟩, hl⟩, rfl⟩

def active (i : ℕ) (ω : SpatialSample starDim) : Set (Record i) :=
  {r | ω ∈ downCylinder r.val}

/-- A disjoint enumeration of the generation. Siblings at the same site
remain separate summands. -/
def downEquiv (z : Site starDim) (ω : SpatialSample starDim) (i : ℕ) :
    active i ω ≃ desc z ω i (originVertex z ω) := by
  let f (r : active i ω) : desc z ω i (originVertex z ω) :=
    ⟨⟨(0, word r.val.val), down_word_mem _ ω r.property⟩,
      (mem_desc_origin_iff _ _ _ _).mpr ⟨rfl, (word_length _).trans r.val.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    exact Subtype.ext (Subtype.ext (down_inj ω a.property b.property
      (congrArg (fun v ↦ v.val.val.2) he)))
  · rintro ⟨⟨⟨n,w⟩, hv⟩, hd⟩
    obtain ⟨hn, hw⟩ : n = 0 ∧ w.length = i := (mem_desc_origin_iff _ _ _ _).mp hd
    subst n
    obtain ⟨l, hl, hword⟩ := down_exists ω w hv
    subst w
    exact ⟨⟨⟨l, (word_length l).symm.trans hw⟩, hl⟩, rfl⟩

theorem downEquiv_val (z : Site starDim) (ω : SpatialSample starDim) (i : ℕ) (r : active i ω) :
    (downEquiv z ω i r).val.val = (0, word r.val.val) := rfl

/-! ### Disintegrating the two sums by the countable path records -/

theorem up_integral (p : CriticalOffspring) (i : ℕ)
    (G : List (Dir starDim) → SpatialSample starDim → ℝ≥0∞) (hG : ∀ s, Measurable (G s)) :
    (∫⁻ ω, G (upSteps ω i) ω ∂spatialLaw p starDim) =
    ∑' r : Record i, ∫⁻ ω in upCylinder r.val, G (r.val.map Prod.snd) ω ∂spatialLaw p starDim := by
  let f (r : Record i) := (upCylinder r.val).indicator (G (r.val.map Prod.snd))
  have he (ω : SpatialSample starDim) : G (upSteps ω i) ω = ∑' r, f r ω := by
    obtain ⟨r, hr, hu⟩ := unique_up i ω
    rw [tsum_eq_single r (fun t ht ↦ Set.indicator_of_notMem (fun h ↦ ht (hu t h)) _),
      Set.indicator_of_mem hr]
    have h := up_steps _ _ hr
    rw [r.property] at h
    rw [h]
  simp_rw [he]
  rw [lintegral_tsum (f := f) (fun r ↦ ((hG _).indicator (measurable_upCylinder r.val)).aemeasurable)]
  exact tsum_congr fun r ↦ lintegral_indicator (measurable_upCylinder r.val) _

theorem down_integral (p : CriticalOffspring) (i : ℕ) (z : Site starDim)
    (G : List (Dir starDim) → List ℕ → SpatialSample starDim → ℝ≥0∞) (hG : ∀ s w, Measurable (G s w)) :
    (∫⁻ ω, ∑' v : desc z ω i (originVertex z ω),
      G (downSteps ω v.val.val.2) v.val.val.2 ω ∂spatialLaw p starDim) =
    ∑' r : Record i, ∫⁻ ω in downCylinder r.val,
      G (turn (r.val.map Prod.snd)) (word r.val) ω ∂spatialLaw p starDim := by
  let f (r : Record i) := (downCylinder r.val).indicator
    (G (turn (r.val.map Prod.snd)) (word r.val))
  have he (ω : SpatialSample starDim) : (∑' v : desc z ω i (originVertex z ω),
      G (downSteps ω v.val.val.2) v.val.val.2 ω) = ∑' r, f r ω := by
    rw [← (downEquiv z ω i).tsum_eq]
    let g := fun r : Record i ↦ G (turn (r.val.map Prod.snd)) (word r.val) ω
    refine Eq.trans (b := ∑' r : active i ω, g r.val) ?_ ?_
    · apply tsum_congr
      intro r
      rw [downEquiv_val]
      exact congrArg (fun s ↦ G s (word r.val.val) ω) (down_steps _ ω r.property)
    · rw [tsum_subtype (active i ω) g]
      rfl
  simp_rw [he]
  rw [lintegral_tsum (f := f) (fun r ↦ ((hG _ _).indicator (measurable_downCylinder r.val)).aemeasurable)]
  exact tsum_congr fun r ↦ lintegral_indicator (measurable_downCylinder r.val) _

end AncestorPath


/-- Tests for which the parent direction is still available. Only the values
on pairs of actual vertices are used. Outside that domain one can extend by zero. -/
abbrev OrientedTest := Site starDim → SpatialSample starDim → Address → Address → ℝ≥0∞

structure IsOrientedTest (H : OrientedTest) : Prop where
  measurable : ∀ x a b, Measurable (fun ω ↦ H x ω a b)
  invariant : ∀ {x ω z η} (E : ParentIso x ω z η) (a b : (eternalTree x ω).vertices),
    H x ω a b = H z η (E.e a) (E.e b)

open AncestorPath

/-- Ordered path kernel, with one specified family, child and direction per
edge. The two arguments are always the upper and lower endpoint respectively. -/
theorem ancestor_cylinder (p : CriticalOffspring) (l : List Edge) (x z : Site starDim)
    (hz : z = top l x) (H : OrientedTest) (hH : IsOrientedTest H) :
    (∫⁻ ω in upCylinder l, H x ω (l.length, []) (0, []) ∂spatialLaw p starDim) =
      ∫⁻ ω in downCylinder l, H z ω (0, []) (0, word l) ∂spatialLaw p starDim := by
  subst z
  rw [← cylinder_map, lintegral_map (hH.measurable _ _ _) (measurable_climb l)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_upCylinder l)] with ω hω
  obtain ⟨E, h1, h2⟩ := cylinder_iso l x ω hω
  have h := hH.invariant E (anc x ω l.length (originVertex x ω)) (originVertex x ω)
  rw [h1, h2, anc_origin_val] at h
  exact h

private theorem desc_address (z : Site starDim) (ω : SpatialSample starDim) (i : ℕ)
    (v : desc z ω i (originVertex z ω)) : v.val.val = (0, v.val.val.2) :=
  Prod.ext ((mem_desc_origin_iff _ _ _ _).mp v.property).1 rfl

/-- Fixed endpoints and two prescribed step sequences. After summing the
family records the right hand side counts each actual descendant separately. -/
theorem ancestor_path_transport (p : CriticalOffspring) (i : ℕ) (x z : Site starDim)
    (s t : List (Dir starDim)) (hs : s.length = i) (ht : t = turn s)
    (hz : z = x + (s.map dirVec).sum) (H : OrientedTest) (hH : IsOrientedTest H) :
    (∫⁻ ω, if upSteps ω i = s then
      H x ω (anc x ω i (originVertex x ω)) (originVertex x ω) else 0 ∂spatialLaw p starDim) =
    ∫⁻ ω, ∑' u : desc z ω i (originVertex z ω),
      if downSteps ω u.val.val.2 = t then H z ω (originVertex z ω) u.val else 0
      ∂spatialLaw p starDim := by
  subst i
  subst t
  let A (v : List (Dir starDim)) (ω : SpatialSample starDim) :=
    if v = s then H x ω (s.length, []) (0, []) else 0
  let B (v : List (Dir starDim)) (w : List ℕ) (ω : SpatialSample starDim) :=
    if v = turn s then H z ω (0, []) (0, w) else 0
  have ha (v) : Measurable (A v) := by
    by_cases hv : v = s
    · simp only [A, hv, ite_true]; exact hH.measurable _ _ _
    · simp only [A, hv, ite_false]; exact measurable_const
  have hb (v w) : Measurable (B v w) := by
    by_cases hv : v = turn s
    · simp only [B, hv, ite_true]; exact hH.measurable _ _ _
    · simp only [B, hv, ite_false]; exact measurable_const
  simp only [anc_origin_val]
  refine (up_integral p s.length A ha).trans (Eq.trans ?_
    ((down_integral p s.length z B hb).symm.trans ?_))
  · apply tsum_congr
    intro r
    by_cases h : r.val.map Prod.snd = s
    · have he : z = top r.val x := by
        rw [hz, top_eq]
        have hm := congrArg (fun v : List (Dir starDim) ↦ x + (v.map dirVec).sum) h
        simp only [List.map_map] at hm
        exact hm.symm
      have hc := ancestor_cylinder p r.val x z he H hH
      rw [r.property] at hc
      simpa only [A, B, h, ite_true] using hc
    · have ht : turn (r.val.map Prod.snd) ≠ turn s := fun he ↦
        h (Function.Involutive.injective turn_turn he)
      simp only [A, B, ite_eq_right h, ite_eq_right ht, lintegral_zero]
  · apply lintegral_congr
    intro ω
    apply tsum_congr
    intro v
    exact congrArg (fun b ↦ if downSteps ω v.val.val.2 = turn s then
      H z ω (0, []) b else 0) (desc_address z ω _ v).symm

theorem tsum_desc_zero (x : Site starDim) (ω : SpatialSample starDim) (a : (eternalTree x ω).vertices)
    (F : (eternalTree x ω).vertices → ℝ≥0∞) :
    (∑' v : desc x ω 0 a, F v.val) = F a := by
  rw [tsum_eq_single (⟨a, rfl⟩ : desc x ω 0 a)]
  exact fun v hv ↦ (hv (Subtype.ext v.property)).elim

private theorem up_expansion (p : CriticalOffspring) (i : ℕ) (x : Site starDim)
    (H : OrientedTest) (hH : IsOrientedTest H) :
    (∫⁻ ω, H x ω (anc x ω i (originVertex x ω)) (originVertex x ω) ∂spatialLaw p starDim) =
      ∑' r : Record i, ∫⁻ ω in upCylinder r.val, H x ω (i, []) (0, []) ∂spatialLaw p starDim := by
  simp only [anc_origin_val]
  exact up_integral p i (fun _ ω ↦ H x ω (i, []) (0, [])) (fun _ ↦ hH.measurable _ _ _)

private theorem down_expansion (p : CriticalOffspring) (i : ℕ) (z : Site starDim)
    (H : OrientedTest) (hH : IsOrientedTest H) :
    (∫⁻ ω, ∑' u : desc z ω i (originVertex z ω), H z ω (originVertex z ω) u.val
      ∂spatialLaw p starDim) =
      ∑' r : Record i, ∫⁻ ω in downCylinder r.val,
        H z ω (0, []) (0, word r.val) ∂spatialLaw p starDim := by
  refine Eq.trans ?_ (down_integral p i z (fun _ w ω ↦ H z ω (0, []) (0, w))
    (fun _ _ ↦ hH.measurable _ _ _))
  exact lintegral_congr fun ω ↦ tsum_congr fun v ↦
    congrArg (H z ω (0, [])) (desc_address z ω i v)

/-- Directed version for the most recent common ancestor decomposition.
For a nonempty record translation of the starting site is a bijection of
the entire lattice. Tonelli applies without any integrability assumption. -/
theorem ancestor_transport_oriented (p : CriticalOffspring) (i : ℕ)
    (H : OrientedTest) (hH : IsOrientedTest H) :
    (∑' x : Site starDim, ∫⁻ ω,
      H x ω (anc x ω i (originVertex x ω)) (originVertex x ω) ∂spatialLaw p starDim) =
    ∑' z : Site starDim, ∫⁻ ω, ∑' u : desc z ω i (originVertex z ω),
      H z ω (originVertex z ω) u.val ∂spatialLaw p starDim := by
  cases i with
  | zero =>
    apply tsum_congr
    intro x
    exact lintegral_congr fun ω ↦
      (tsum_desc_zero x ω (originVertex x ω) (fun u ↦ H x ω (originVertex x ω) u)).symm
  | succ i =>
    simp_rw [up_expansion p _ _ H hH, down_expansion p _ _ H hH]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun z (r : Record (i+1)) ↦
      ∫⁻ ω in downCylinder r.val, H z ω (0, []) (0, word r.val) ∂spatialLaw p starDim)]
    apply tsum_congr
    intro r
    let e := Equiv.addRight (r.val.map (fun q ↦ dirVec q.2)).sum
    conv_rhs => rw [← e.tsum_eq]
    apply tsum_congr
    intro x
    have he : e x = top r.val x := (top_eq _ _).symm
    have h := ancestor_cylinder p r.val x (e x) he H hH
    rw [r.property] at h
    exact h


section ForgetOrder

local instance : MeasurableSpace Address := ⊤

/-- Extend a quotient test by zero at missing addresses. -/
def biTest (H : BiClass starDim → ℝ≥0∞) : OrientedTest := fun x ω a b ↦
  if h : a ∈ (eternalTree x ω).vertices ∧ b ∈ (eternalTree x ω).vertices then
    H (at2 (eternalTree x ω) ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

theorem biTest_apply (H : BiClass starDim → ℝ≥0∞) (x : Site starDim) (ω : SpatialSample starDim)
    (a b : (eternalTree x ω).vertices) :
    biTest H x ω a b = H (at2 (eternalTree x ω) a b) :=
  dite_eq_left ⟨a.property, b.property⟩

theorem isOrientedTest_biTest (H : BiClass starDim → ℝ≥0∞) (hH : Measurable H) :
    IsOrientedTest (biTest H) := by
  constructor
  · intro x a b
    let B := {ω : SpatialSample starDim | a ∈ (eternalTree x ω).vertices ∧
      b ∈ (eternalTree x ω).vertices}
    have hm : MeasurableSet B := (measurable_fst (measurableSet_mem_eternalVertices a)).inter
      (measurable_fst (measurableSet_mem_eternalVertices b))
    have ht := (measurable_eternalTree x).comp (measurable_subtype_coe (p := (· ∈ B)))
    have hp := measurable_at2 (T := fun ω : B ↦ eternalTree x ω.val)
      (fun ω ↦ ⟨a, ω.property.1⟩) (fun ω ↦ ⟨b, ω.property.2⟩) ht measurable_const measurable_const
    exact (hH.comp hp).dite (g := fun _ ↦ 0) measurable_const hm
  · intro x ω z η E a b
    rw [biTest_apply, biTest_apply, E.at2_eq]

/-- Equation (ancestor) after forgetting the labels and plane order. No
assumption of finite support, boundedness or finite total mass is needed. -/
theorem ancestor_transport (p : CriticalOffspring) (i : ℕ)
    (H : BiClass starDim → ℝ≥0∞) (hH : Measurable H) :
    (∑' x : Site starDim, ∫⁻ ω,
      H (at2 (eternalTree x ω) (anc x ω i (originVertex x ω)) (originVertex x ω))
      ∂spatialLaw p starDim) =
    ∑' z : Site starDim, ∫⁻ ω,
      ∑' u : desc z ω i (originVertex z ω),
        H (at2 (eternalTree z ω) (originVertex z ω) u.val)
      ∂spatialLaw p starDim := by
  simpa only [biTest_apply] using
    ancestor_transport_oriented p i (biTest H) (isOrientedTest_biTest H hH)

end ForgetOrder

end BRW.Cut
