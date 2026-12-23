module

public import BRW.OrdinarySpatial
public import LatticeProb.Walk.SimpleRandomWalkKernels.SRWDiag

@[expose] public section

/-! Ordinary spatial trees, §2.2. Path counting, the first-entrance line,
its fresh descendant fields, and the survival and radius estimates. -/

noncomputable section

open LatticeProb MeasureTheory
open scoped ENNReal BigOperators Classical

namespace BRW.Ord

variable {d j : ℕ}

/-! ### The path of a particle -/

abbrev Segment (d j : ℕ) := Fin (j + 1) → Site d

/-- Positions of all ancestors, including the root and the particle itself. -/
def linePath (x : Site d) (t : Sample d) (w : Generation j) : Segment d j :=
  fun i ↦ position x t.2 (w.val.take i)

theorem linePath_last (x : Site d) (t : Sample d) (w : Generation j) :
    linePath x t w (Fin.last j) = position x t.2 w.val := by
  simp [linePath, List.take_of_length_le w.property.le]

def walkSegment (x : Site d) (u : Fin j → Dir d) : Segment d j :=
  fun i ↦ x + pos u i

/-- Pushforward of the product of the uniform direction laws under partial summation. -/
def walkPathLaw [NeZero d] (x : Site d) (j : ℕ) : Measure (Segment d j) :=
  (walkLaw d j).map (walkSegment x)

instance instIsProbabilityMeasureWalkPathLaw [NeZero d] (x : Site d) (j : ℕ) :
    IsProbabilityMeasure (walkPathLaw x j) := by
  unfold walkPathLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

def edgeAddr (w : Generation j) (i : Fin j) : List ℕ := w.val.take (i.val + 1)

private theorem edgeAddr_length (w : Generation j) (i : Fin j) :
    (edgeAddr w i).length = i.val + 1 := by
  simp only [edgeAddr, List.length_take, w.property, Nat.min_eq_left i.isLt]

private theorem edgeAddr_inj (w : Generation j) : Function.Injective (edgeAddr w) := by
  intro i k h
  have he := congrArg List.length h
  rw [edgeAddr_length, edgeAddr_length] at he
  exact Fin.ext (Nat.succ.inj he)

private theorem position_take (x : Site d) (δ : StepField d) (w : Generation j)
    (i : ℕ) (hi : i ≤ j) :
    position x δ (w.val.take i) = x + pos (fun k ↦ δ (edgeAddr w k)) i := by
  induction i with
  | zero => simp [pos_zero]
  | succ i ih =>
    have hl : i < w.val.length := by rw [w.property]; exact hi
    rw [pos_succ _ i hi, ← add_assoc, ← ih (Nat.le_of_succ_le hi)]
    simp only [edgeAddr, List.take_succ_eq_append_getElem hl, position_child]

private theorem linePath_eq (x : Site d) (t : Sample d) (w : Generation j) :
    linePath x t w = walkSegment x (fun i ↦ t.2 (edgeAddr w i)) := by
  funext i
  exact position_take x t.2 w _ (Nat.le_of_lt_succ i.isLt)

private theorem line_preserving [NeZero d] (x : Site d) (c : OffspringField)
    (w : Generation j) :
    MeasurePreserving (fun δ : StepField d ↦ linePath x (c, δ) w)
      (edgeStepLaw d) (walkPathLaw x j) := by
  have he : MeasurePreserving (fun δ : StepField d ↦ fun i ↦ δ (edgeAddr w i))
      (edgeStepLaw d) (walkLaw d j) := by
    rw [walkLaw_eq_pi, ← Measure.infinitePi_eq_pi]
    exact ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (edgeAddr_inj w)⟩
  have hs : MeasurePreserving (walkSegment x) (walkLaw d j) (walkPathLaw x j) :=
    ⟨measurable_of_countable _, rfl⟩
  simp_rw [linePath_eq]
  exact hs.comp he

theorem measurable_linePath (x : Site d) (w : Generation j) :
    Measurable (fun t : Sample d ↦ linePath x t w) :=
  Measurable.of_eval fun _ ↦ (measurable_position x _).comp measurable_snd

variable [NeZero d]

/-- A nonnegative test of the entire ancestral path has the one-walk mean. -/
theorem manyToOne (p : CriticalOffspring) (x : Site d) (j : ℕ)
    (H : Segment d j → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t, ∑' w : Generation j, if w.val ∈ ordinaryTree t.1 then
      H (linePath x t w) else 0 ∂law p d) = ∫⁻ γ, H γ ∂walkPathLaw x j := by
  have hm (w : Generation j) : Measurable (fun t : Sample d ↦
      if w.val ∈ ordinaryTree t.1 then H (linePath x t w) else 0) :=
    Measurable.ite (measurable_fst (measurableSet_mem_ordinaryTree w.val))
      (hH.comp (measurable_linePath x w)) measurable_const
  have hz : Measurable (fun c : OffspringField ↦ ∑' w : Generation j,
      if w.val ∈ ordinaryTree c then (1 : ℝ≥0∞) else 0) :=
    Measurable.tsum fun w ↦ Measurable.ite (measurableSet_mem_ordinaryTree w.val)
      measurable_const measurable_const
  rw [law, lintegral_prod _ (Measurable.tsum hm).aemeasurable]
  calc
    _ = ∫⁻ c, (∑' w : Generation j, if w.val ∈ ordinaryTree c then (1 : ℝ≥0∞) else 0) *
        (∫⁻ γ, H γ ∂walkPathLaw x j) ∂ordinaryLaw p := by
      refine lintegral_congr fun c ↦ ?_
      have hδ (w : Generation j) : Measurable (fun δ : StepField d ↦
          if w.val ∈ ordinaryTree c then H (linePath x (c, δ) w) else 0) :=
        (hm w).comp measurable_prodMk_left
      rw [lintegral_tsum (fun w ↦ (hδ w).aemeasurable), ← ENNReal.tsum_mul_right]
      refine tsum_congr fun w ↦ ?_
      by_cases hw : w.val ∈ ordinaryTree c
      · simp only [hw, ite_true, one_mul]
        exact (line_preserving x c w).lintegral_comp hH
      · simp [hw]
    _ = _ := by rw [lintegral_mul_const _ hz, ordinaryGenerationMean, one_mul]

/-- Endpoint marginal for testing the path formula at a single site. -/
theorem walkPathLaw_last (x y : Site d) (j : ℕ) :
    walkPathLaw x j {γ | γ (Fin.last j) = y} = srwMass j x y := by
  let w : Generation j := ⟨List.replicate j 0, by simp⟩
  rw [← (line_preserving x (fun _ ↦ 0) w).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  simp only [Set.preimage_ofPred_eq, linePath_last]
  exact (position_mass_eq x y w.val).trans (by rw [w.property])

/-! ### Stopping each line at its first visit -/

/-- A path enters at its very last vertex. For length zero this just tests its root. -/
def firstAt (A : Set (Site d)) (j : ℕ) : Set (Segment d j) :=
  {γ | γ (Fin.last j) ∈ A ∧ ∀ i : Fin j, γ i.castSucc ∉ A}

/-- The vertex exists, hits the set, and each of its strict ancestors missed it. -/
def entrance (x : Site d) (A : Set (Site d)) (w : Generation j) : Set (Sample d) :=
  {t | w.val ∈ ordinaryTree t.1 ∧ linePath x t w ∈ firstAt A j}

omit [NeZero d] in
theorem measurableSet_entrance (x : Site d) (A : Set (Site d)) (w : Generation j) :
    MeasurableSet (entrance x A w) :=
  (measurable_fst (measurableSet_mem_ordinaryTree w.val)).inter
    (measurable_linePath x w (Set.to_countable (firstAt A j)).measurableSet)

def entrantsBy (x : Site d) (A : Set (Site d)) (m : ℕ) (t : Sample d) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), ∑' w : Generation k,
    (entrance x A w).indicator (1 : Sample d → ℝ≥0∞) t

def hitBy (x : Site d) (A : Set (Site d)) (m : ℕ) : ℝ≥0∞ :=
  walkPathLaw x m {γ | ∃ i, γ i ∈ A}

omit [NeZero d] in
theorem measurable_entrantsBy (x : Site d) (A : Set (Site d)) (m : ℕ) :
    Measurable (entrantsBy x A m) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.tsum fun w ↦
    measurable_one.indicator (measurableSet_entrance x A w)

private theorem init_preserving (x : Site d) (m : ℕ) :
    MeasurePreserving (fun γ : Segment d (m + 1) ↦ fun i : Fin (m + 1) ↦ γ i.castSucc)
      (walkPathLaw x (m + 1)) (walkPathLaw x m) := by
  have hi : MeasurePreserving (fun u : Fin (m + 1) → Dir d ↦ Fin.init u)
      (walkLaw d (m + 1)) (walkLaw d m) := by
    rw [walkLaw_eq_pi, walkLaw_eq_pi, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
    exact ⟨measurable_of_countable _,
      Measure.map_infinitePi_infinitePi_of_inj (Fin.castSucc_injective m)⟩
  refine ⟨measurable_of_countable _, ?_⟩
  rw [walkPathLaw, walkPathLaw, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _), ← hi.map_eq, Measure.map_map (measurable_of_countable _)
    hi.measurable]
  apply congrArg (fun f ↦ (walkLaw d (m + 1)).map f)
  funext u i
  exact congrArg (x + ·) (pos_init u (Nat.le_of_lt_succ i.isLt)).symm

private theorem hitBy_sum (x : Site d) (A : Set (Site d)) (m : ℕ) :
    hitBy x A m = ∑ j ∈ Finset.range (m + 1), walkPathLaw x j (firstAt A j) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hitBy]
    congr 1
    ext γ
    constructor
    · rintro ⟨i, hi⟩
      have h : i = Fin.last 0 := Fin.ext (by omega)
      exact ⟨h ▸ hi, fun i ↦ Fin.elim0 i⟩
    · exact fun h ↦ ⟨_, h.1⟩
  | succ m ih =>
    let E := {γ : Segment d m | ∃ i, γ i ∈ A}
    let early := (fun γ : Segment d (m + 1) ↦ fun i : Fin (m + 1) ↦ γ i.castSucc) ⁻¹' E
    have hd : Disjoint early (firstAt A (m + 1)) :=
      Set.disjoint_left.mpr fun _ ⟨i, hi⟩ h ↦ h.2 i hi
    have he : {γ : Segment d (m + 1) | ∃ i, γ i ∈ A} = early ∪ firstAt A (m + 1) := by
      ext γ
      change (∃ i, γ i ∈ A) ↔ (∃ i : Fin (m + 1), γ i.castSucc ∈ A) ∨
        (γ (Fin.last (m + 1)) ∈ A ∧ ∀ i : Fin (m + 1), γ i.castSucc ∉ A)
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : ∃ k : Fin (m + 1), γ k.castSucc ∈ A
        · exact Or.inl h
        push Not at h
        refine Or.inr ⟨?_, h⟩
        cases i using Fin.lastCases with
        | last => exact hi
        | cast k => exact (h k hi).elim
      · rintro (⟨i, hi⟩ | ⟨hl, _⟩)
        · exact ⟨_, hi⟩
        · exact ⟨_, hl⟩
    rw [Finset.sum_range_succ, ← ih, hitBy, he,
      measure_union hd (Set.to_countable _).measurableSet,
      (init_preserving x m).measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
    rfl

private theorem mean_count (p : CriticalOffspring) (m : ℕ)
    (E : ∀ k, Generation k → Set (Sample d)) (hE : ∀ k w, MeasurableSet (E k w)) :
    (∫⁻ t, ∑ k ∈ Finset.range (m + 1), ∑' w : Generation k,
      (E k w).indicator (1 : Sample d → ℝ≥0∞) t ∂law p d) =
      ∑ k ∈ Finset.range (m + 1), ∑' w : Generation k, law p d (E k w) := by
  have hm (k : ℕ) (w : Generation k) : Measurable ((E k w).indicator (1 : Sample d → ℝ≥0∞)) :=
    measurable_one.indicator (hE k w)
  rw [lintegral_finsetSum _ fun k _ ↦ Measurable.tsum (hm k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_tsum (fun w ↦ (hm k w).aemeasurable)]
  exact tsum_congr fun w ↦ lintegral_indicator_one (hE k w)

/-- The walk can enter only once for the first time. On the tree we count one
particle per line, with no further count below a stopped vertex. -/
theorem firstEntrance_mean (p : CriticalOffspring) (x : Site d)
    (A : Set (Site d)) (m : ℕ) :
    (∫⁻ t, entrantsBy x A m t ∂law p d) = hitBy x A m := by
  rw [hitBy_sum]
  unfold entrantsBy
  rw [lintegral_finsetSum _ fun k _ ↦ Measurable.tsum fun w : Generation k ↦
    measurable_one.indicator (measurableSet_entrance x A w)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hA := (Set.to_countable (firstAt A k)).measurableSet
  rw [← lintegral_indicator_one hA, ← manyToOne p x k _ (measurable_one.indicator hA)]
  refine lintegral_congr fun t ↦ tsum_congr fun w ↦ ?_
  simp only [Set.indicator_apply, entrance, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> tauto

/-! ### The field below a stopped particle

The only degrees read on the way to a vertex are those of its strict
ancestors. The directions read are the incoming steps, including its own.
The unused direction at the original root supplies the unused coordinate of
the new sample, so even tests of that coordinate have the product law. -/

section Subtree

omit [NeZero d]

def history (w : Generation j) (t : Sample d) : (Fin j → ℕ) × (Fin j → Dir d) :=
  (fun i ↦ t.1 (w.val.take i), fun i ↦ t.2 (edgeAddr w i))

def belowEdge (w v : List ℕ) : List ℕ := if v = [] then [] else w ++ v

def subtree (w : List ℕ) (t : Sample d) : Sample d :=
  (fun v ↦ t.1 (w ++ v), fun v ↦ t.2 (belowEdge w v))

theorem measurable_subtree (w : List ℕ) : Measurable (subtree (d := d) w) :=
  (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)

theorem mem_subtree (t : Sample d) (w v : List ℕ) :
    w ++ v ∈ ordinaryTree t.1 ↔
      w ∈ ordinaryTree t.1 ∧ v ∈ ordinaryTree (subtree w t).1 := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v k ih =>
    rw [← List.append_assoc, child_mem_ordinaryTree, ih, child_mem_ordinaryTree, and_assoc]
    rfl

theorem position_subtree (x : Site d) (t : Sample d) (w v : List ℕ) :
    position x t.2 (w ++ v) = position x t.2 w + position 0 (subtree w t).2 v := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v k ih =>
    rw [← List.append_assoc, position_child, ih, position_child, add_assoc]
    simp [subtree, belowEdge]

end Subtree

-- The field splitting and product permutation arguments are the generic
-- ones used privately in ProofEmptyBondOccupation and ProofZhuVisitDeficit.
private theorem readField_preserving {I J A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : I → J) (hf : Function.Injective f) :
    MeasurePreserving (fun X : J → A ↦ fun i ↦ X (f i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
  ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (f i),
    Measure.map_infinitePi_infinitePi_of_inj hf⟩

private theorem splitField_preserving {I J K A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : I ⊕ J → K) (hf : Function.Injective f) :
    MeasurePreserving (fun X : K → A ↦ ((fun i : I ↦ X (f (.inl i))),
      (fun j : J ↦ X (f (.inr j)))))
      (BranchingProcess.fieldMeasure μ)
      ((BranchingProcess.fieldMeasure μ).prod (BranchingProcess.fieldMeasure μ)) := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ A)
  have he : MeasurePreserving E.symm
      ((BranchingProcess.fieldMeasure (ι := I) μ).prod (BranchingProcess.fieldMeasure (ι := J) μ))
      (BranchingProcess.fieldMeasure μ) := by
    refine ⟨E.symm.measurable, ?_⟩
    change ((Measure.infinitePi (fun _ : I ↦ μ)).prod (Measure.infinitePi (fun _ : J ↦ μ))).map
      E.symm = Measure.infinitePi (fun _ : I ⊕ J ↦ μ)
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpre : E.symm ⁻¹' Set.pi (↑s) t =
        (Set.pi (↑s.toLeft) fun i ↦ t (.inl i)) ×ˢ (Set.pi (↑s.toRight) fun j ↦ t (.inr j)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Finset.mem_toLeft, Finset.mem_toRight]
      constructor
      · intro h
        exact ⟨fun i hi ↦ h (.inl i) hi, fun j hj ↦ h (.inr j) hj⟩
      · rintro ⟨hl, hr⟩ (i | j) hi
        · exact hl i hi
        · exact hr j hi
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
      hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ ht (.inl i)),
      Measure.infinitePi_pi _ (fun j _ ↦ ht (.inr j)),
      ← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]
    simp
  exact (he.symm E.symm).comp (readField_preserving μ f hf)

private theorem regroupProduct_preserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun q : (A × B) × (C × D) ↦ ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hs : MeasurePreserving (fun q : B × C × D ↦ (q.2.1,q.1,q.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
        ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm
    MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod hs).comp (measurePreserving_prodAssoc a b (c.prod d)))

private theorem degree_split_inj (w : Generation j) :
    Function.Injective (Sum.elim (fun i : Fin j ↦ w.val.take i) (w.val ++ ·)) := by
  have hl (i : Fin j) : (w.val.take i).length = i.val := by
    rw [List.length_take, w.property, Nat.min_eq_left i.isLt.le]
  have hne (i : Fin j) (v : List ℕ) : w.val.take i ≠ w.val ++ v := by
    intro h
    have he := congrArg List.length h
    rw [hl, List.length_append, w.property] at he
    omega
  rintro (i | u) (k | v) h
  · exact congrArg Sum.inl (Fin.ext ((hl i).symm.trans ((congrArg List.length h).trans (hl k))))
  · exact (hne i v h).elim
  · exact (hne k u h.symm).elim
  · exact congrArg Sum.inr (List.append_cancel_left h)

private theorem edge_split_inj (w : Generation j) :
    Function.Injective (Sum.elim (edgeAddr w) (belowEdge w.val)) := by
  have hne (i : Fin j) (v : List ℕ) : edgeAddr w i ≠ belowEdge w.val v := by
    intro h
    have he := congrArg List.length h
    rw [edgeAddr_length, belowEdge] at he
    cases v with
    | nil => simp at he
    | cons a v =>
      simp only [List.cons_ne_nil, ite_false, List.length_append, w.property, List.length_cons] at he
      omega
  rintro (i | u) (k | v) h
  · exact congrArg Sum.inl (edgeAddr_inj w h)
  · exact (hne i v h).elim
  · exact (hne k u h.symm).elim
  · change belowEdge w.val u = belowEdge w.val v at h
    cases u <;> cases v <;> simp_all [belowEdge]

/-- Joint law of all ancestral observations and the entire descendant sample.
It holds for each fixed address before imposing any event on the observations. -/
theorem history_subtree_law (p : CriticalOffspring) (w : Generation j) :
    MeasurePreserving (fun t : Sample d ↦ (history w t, subtree w.val t)) (law p d)
      (((Measure.pi fun _ : Fin j ↦ p.μ.toMeasure).prod (walkLaw d j)).prod (law p d)) := by
  rw [walkLaw_eq_pi, ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact (regroupProduct_preserving _ _ _ _).comp
    ((splitField_preserving p.μ.toMeasure _ (degree_split_inj w)).prod
      (splitField_preserving (stepLaw d) _ (edge_split_inj w)))

/-- On the event of first entrance the subtree is a fresh ordinary tree.
The identity also covers entrance at time zero and events of mass zero. -/
theorem firstEntrance_prod (p : CriticalOffspring) (x : Site d) (A : Set (Site d))
    (w : Generation j) (B : Set (Sample d)) (hB : MeasurableSet B) :
    law p d (entrance x A w ∩ subtree w.val ⁻¹' B) =
      law p d (entrance x A w) * law p d B := by
  obtain ⟨u, rfl⟩ := w
  let w : Generation u.length := ⟨u, rfl⟩
  let E := {z : (Fin u.length → ℕ) × (Fin u.length → Dir d) |
    (∀ i : Fin u.length, u[i] < z.1 i) ∧ walkSegment x z.2 ∈ firstAt A u.length}
  have hE := (Set.to_countable E).measurableSet
  have he : entrance x A w = history w ⁻¹' E := by
    ext t
    change (u ∈ ordinaryTree t.1 ∧ linePath x t w ∈ firstAt A u.length) ↔ _
    rw [linePath_eq]
    rfl
  have hm := history_subtree_law (d := d) p w
  have h₁ : law p d (entrance x A w) =
      ((Measure.pi fun _ : Fin u.length ↦ p.μ.toMeasure).prod (walkLaw d u.length)) E := by
    rw [he]
    exact (measurePreserving_fst.comp hm).measure_preimage hE.nullMeasurableSet
  rw [h₁, he, ← Measure.prod_prod]
  exact hm.measure_preimage (hE.prod hB).nullMeasurableSet

/-- Count only first entrants whose descendant sample lies in the mark event. -/
def markedEntrantsBy (x : Site d) (A : Set (Site d)) (m : ℕ)
    (B : Set (Sample d)) (t : Sample d) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), ∑' w : Generation k,
    (entrance x A w ∩ subtree w.val ⁻¹' B).indicator (1 : Sample d → ℝ≥0∞) t

omit [NeZero d] in
theorem measurable_markedEntrantsBy (x : Site d) (A : Set (Site d)) (m : ℕ)
    (B : Set (Sample d)) (hB : MeasurableSet B) : Measurable (markedEntrantsBy x A m B) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.tsum fun w ↦
    measurable_one.indicator ((measurableSet_entrance x A w).inter (measurable_subtree w.val hB))

theorem markedEntrantsBy_mean (p : CriticalOffspring) (x : Site d) (A : Set (Site d))
    (m : ℕ) (B : Set (Sample d)) (hB : MeasurableSet B) :
    (∫⁻ t, markedEntrantsBy x A m B t ∂law p d) = hitBy x A m * law p d B := by
  rw [← firstEntrance_mean p x A m]
  unfold markedEntrantsBy entrantsBy
  rw [mean_count p m _ (fun _ w ↦ (measurableSet_entrance x A w).inter
        (measurable_subtree w.val hB)),
      mean_count p m _ (fun _ w ↦ measurableSet_entrance x A w), Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun w ↦ firstEntrance_prod p x A w B hB

/-! ### Stopping the squared Euclidean norm martingale

Work directly on the finite uniform word space. Averaging over the last
letter with an arbitrary fixed prefix is conditional expectation given the
past. Thus we can prove the bounded stopping identity by finite sums. -/

section Stopping

omit [NeZero d]

/-- First hit of A, capped at the length of the word. -/
def stop (A : Set (Site d)) (u : Fin j → Dir d) : ℕ :=
  Nat.find (show ∃ i, i = j ∨ pos u i ∈ A from ⟨j, Or.inl rfl⟩)

private theorem stop_spec (A : Set (Site d)) (u : Fin j → Dir d) :
    stop A u ≤ j ∧ (stop A u = j ∨ pos u (stop A u) ∈ A) ∧
      ∀ i < stop A u, pos u i ∉ A := by
  have h : ∃ i, i = j ∨ pos u i ∈ A := ⟨j, Or.inl rfl⟩
  exact ⟨Nat.find_min' h (Or.inl rfl), Nat.find_spec h,
    fun _ hi ha ↦ Nat.find_min h hi (Or.inr ha)⟩

private theorem stop_mem {A : Set (Site d)} {u : Fin j → Dir d}
    (h : ∃ i ≤ j, pos u i ∈ A) : pos u (stop A u) ∈ A := by
  obtain ⟨i, hi, ha⟩ := h
  obtain ⟨_, he | hm, hmin⟩ := stop_spec A u
  · have hle := le_of_not_gt (fun hl ↦ hmin i hl ha)
    rwa [show stop A u = i by omega]
  · exact hm

def extendWord (u : Fin j → Dir d) (a : Dir d) : Fin (j + 1) → Dir d :=
  Fin.snoc u a

private theorem pos_extend (u : Fin j → Dir d) (a : Dir d) {i : ℕ} (hi : i ≤ j) :
    pos (extendWord u a) i = pos u i := by
  simpa only [extendWord, Fin.init_snoc] using (pos_init (extendWord u a) hi).symm

private theorem stop_extend (A : Set (Site d)) (u : Fin j → Dir d) (a : Dir d) :
    stop A (extendWord u a) = if pos u (stop A u) ∈ A then stop A u else j + 1 := by
  let v := extendWord u a
  obtain ⟨hu, hstop, hmin⟩ := stop_spec A u
  obtain ⟨hv, hend, hearly⟩ := stop_spec A v
  have hle : stop A u ≤ stop A v := by
    by_contra! h
    apply hmin _ h
    rw [← pos_extend u a (h.le.trans hu)]
    exact hend.resolve_left (by omega)
  change stop A v = _
  split_ifs with h
  · refine le_antisymm (le_of_not_gt fun hgt ↦ hearly _ hgt ?_) hle
    simpa only [v, pos_extend u a hu] using h
  · have he := hstop.resolve_right h
    by_contra hne
    apply h
    rw [← pos_extend u a hu, show stop A u = stop A v by omega]
    exact hend.resolve_left hne

private def stoppedM (A : Set (Site d)) (u : Fin j → Dir d) : ℝ :=
  sqNorm (pos u (stop A u)) - (stop A u : ℝ)

/-- Given the prefix, the centered stopped process is unchanged on average. -/
private theorem stoppedM_step (A : Set (Site d)) (u : Fin j → Dir d) :
    ∑ a : Dir d, stoppedM A (extendWord u a) = ∑ _a : Dir d, stoppedM A u := by
  obtain ⟨hu, he, _⟩ := stop_spec A u
  by_cases h : pos u (stop A u) ∈ A
  · exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [stoppedM, stop_extend, h, ite_true, pos_extend u a hu]
  have hstep (a : Dir d) : pos (extendWord u a) (j + 1) = pos u j + dirVec a := by
    rw [pos_succ _ _ (Nat.lt_succ_self j), pos_extend u a le_rfl]
    change _ + dirVec (extendWord u a (Fin.last j)) = _
    rw [extendWord, Fin.snoc_last]
  simp only [stoppedM, stop_extend, ite_eq_right h, hstep]
  simp only [he.resolve_right h, Nat.cast_succ]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, dirVec_neg, ← sub_eq_add_neg]
  linarith only [sqNorm_sub_add_sqNorm_add (pos u j) (dirVec (i, true)), sqNorm_dirVec i]

private theorem stoppedM_sum (A : Set (Site d)) (m : ℕ) :
    ∑ u : Fin m → Dir d, stoppedM A u = 0 := by
  induction m with
  | zero =>
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [stoppedM, Nat.eq_zero_of_le_zero (stop_spec A u).1, pos_zero]
  | succ m ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Dir d)).sum_comp (stoppedM A),
      Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ u : Fin m → Dir d, ∑ a : Dir d, stoppedM A (extendWord u a)) = 0
    simp_rw [stoppedM_step]
    rw [Finset.sum_comm]
    simp [ih]

private theorem dist_sq_le_sqNorm (x : Site d) : dist x 0 ^ 2 ≤ sqNorm x := by
  have h : dist x 0 ≤ Real.sqrt (sqNorm x) := by
    apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : (x i : ℝ)^2 ≤ sqNorm x :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k : ℝ)) (Finset.mem_univ i)
    simpa only [Int.dist_eq', Pi.zero_apply, sub_zero, Int.cast_abs, Real.sqrt_sq_eq_abs]
      using Real.sqrt_le_sqrt hi
  exact (pow_le_pow_left₀ dist_nonneg h 2).trans_eq (Real.sq_sqrt (sqNorm_nonneg x))

end Stopping

/-- Bounded optional stopping, including words of length zero. -/
private theorem stopped_sqNorm_mean (A : Set (Site d)) (m : ℕ) :
    (∫ u, sqNorm (pos u (stop A u)) ∂walkLaw d m) =
      ∫ u, (stop A u : ℝ) ∂walkLaw d m := by
  rw [← sub_eq_zero, ← integral_sub Integrable.of_finite Integrable.of_finite]
  change (∫ u, stoppedM A u ∂walkLaw d m) = 0
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, walkLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    walkPMF_apply, ← Finset.smul_sum, stoppedM_sum, smul_zero]

/-- Hitting a max-norm sphere forces the squared Euclidean norm at the
bounded stopping time to be at least the square of its radius. -/
theorem hitBy_sphere_le (r : ℝ) (m : ℕ) :
    r ^ 2 * (hitBy (0 : Site d) (Metric.sphere 0 r) m).toReal ≤ m := by
  let A := Metric.sphere (0 : Site d) r
  let E := {u : Fin m → Dir d | ∃ i ≤ m, pos u i ∈ A}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  have hp : hitBy (0 : Site d) A m = walkLaw d m E := by
    rw [hitBy, walkPathLaw, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, walkSegment, zero_add, E]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Nat.le_of_lt_succ i.isLt, hi⟩,
      fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, ha⟩⟩
  change r ^ 2 * (hitBy (0 : Site d) A m).toReal ≤ _
  rw [hp, mul_comm, ← smul_eq_mul, ← measureReal_def, ← integral_indicator_const _ hE]
  calc
    _ ≤ ∫ u, sqNorm (pos u (stop A u)) ∂walkLaw d m := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro u
      by_cases hu : u ∈ E
      · have hdist : dist (pos u (stop A u)) 0 = r := stop_mem (A := A) (u := u) hu
        rw [Set.indicator_of_mem hu, ← hdist]
        exact dist_sq_le_sqNorm _
      · rw [Set.indicator_of_notMem hu]
        exact sqNorm_nonneg _
    _ = ∫ u, (stop A u : ℝ) ∂walkLaw d m := stopped_sqNorm_mean A m
    _ ≤ ∫ _u, (m : ℝ) ∂walkLaw d m :=
      integral_mono Integrable.of_finite Integrable.of_finite
        (fun u ↦ Nat.cast_le.mpr (stop_spec A u).1)
    _ = _ := by simp

/-! ### Splitting the radius event at the sphere -/

section Geometry

omit [NeZero d]

-- Integer coordinates rule out a limit of distances just below the threshold.
private theorem dist_le_of_lt_succ (x : Site d) (n : ℕ)
    (h : dist x 0 < (n : ℝ) + 1) : dist x 0 ≤ (n : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hi := (dist_le_pi_dist x 0 i).trans_lt h
  simp only [Int.dist_eq', Pi.zero_apply, sub_zero, Int.abs_eq_natAbs, Int.cast_natCast] at hi ⊢
  have hlt : (x i).natAbs < n + 1 := by exact_mod_cast hi
  exact_mod_cast Nat.le_of_lt_succ hlt

private theorem radius_witness (t : Sample d) (n : ℕ) (hn : 0 < n)
    (h : ENNReal.ofReal (n : ℝ) ≤ radius t) :
    ∃ v ∈ ordinaryTree t.1, (n : ℝ) ≤ dist (position 0 t.2 v) 0 := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra! hmiss
    have hb : radius t ≤ ENNReal.ofReal (n : ℝ) := by
      refine iSup_le fun v ↦ ?_
      split_ifs with hv
      · refine ENNReal.ofReal_le_ofReal (dist_le_of_lt_succ _ n ?_)
        simpa only [Nat.cast_succ] using hmiss v hv
      · exact bot_le
    have hlt : ENNReal.ofReal (n : ℝ) < ENNReal.ofReal ((n + 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by simp)
    exact (not_lt_of_ge (h.trans hb)) hlt

private theorem step_dist (x : Site d) (a : Dir d) : dist x (x + dirVec a) ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  obtain ⟨k, b⟩ := a
  rw [Int.dist_eq']
  cases b <;> by_cases h : i = k <;> simp [dirVec, h]

/-- The first prefix reaching the threshold hits it exactly by the unit-step property. -/
private theorem sphere_prefix (δ : StepField d) (v : List ℕ) (r : ℕ) (hr : 0 < r)
    (hv : (r : ℝ) ≤ dist (position 0 δ v) 0) :
    ∃ k ≤ v.length, dist (position 0 δ (v.take k)) 0 = (r : ℝ) ∧
      ∀ i < k, dist (position 0 δ (v.take i)) 0 < (r : ℝ) := by
  let D (i : ℕ) := dist (position 0 δ (v.take i)) 0
  have hx : ∃ k, (r : ℝ) ≤ D k := ⟨v.length, by simpa [D] using hv⟩
  let k := Nat.find hx
  have hk : k ≤ v.length := Nat.find_min' hx (by simpa [D] using hv)
  have hfirst : (r : ℝ) ≤ D k := Nat.find_spec hx
  have hprev (i : ℕ) (hi : i < k) : D i < (r : ℝ) := lt_of_not_ge (Nat.find_min hx hi)
  refine ⟨k, hk, le_antisymm ?_ hfirst, hprev⟩
  apply dist_le_of_lt_succ
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from by
    intro hz
    rw [hz] at hfirst
    simp [D, hr.ne'] at hfirst)
  have hlt : i < v.length := by omega
  have hsm := hprev i (by omega)
  rw [hi, List.take_succ_eq_append_getElem hlt, position_child]
  exact (dist_triangle _ (position 0 δ (v.take i)) _).trans_lt
    ((add_lt_add_of_le_of_lt (by rw [dist_comm]; exact step_dist _ _) hsm).trans_eq (add_comm _ _))

private theorem subtree_radius (t : Sample d) (w v : List ℕ) (r : ℝ)
    (hw : dist (position 0 t.2 w) 0 = r) (hv : w ++ v ∈ ordinaryTree t.1)
    (hfar : 2 * r ≤ dist (position 0 t.2 (w ++ v)) 0) :
    ENNReal.ofReal r ≤ radius (subtree w t) := by
  rw [position_subtree, dist_zero_right] at hfar
  rw [dist_zero_right] at hw
  have h : r ≤ dist (position 0 (subtree w t).2 v) 0 := by
    rw [dist_zero_right]
    linarith only [hw, hfar.trans (norm_add_le _ _)]
  unfold radius
  refine le_iSup_of_le v ?_
  rw [ite_eq_left ((mem_subtree t w v).mp hv).2]
  exact ENNReal.ofReal_le_ofReal h

private theorem large_radius_cases (t : Sample d) (r : ℕ) (hr : 0 < r) (m : ℕ)
    (h : ENNReal.ofReal (2 * (r : ℝ)) ≤ radius t) :
    t.1 ∈ ordinaryReachesHeight m ∨
      ∃ k ≤ m, ∃ w : Generation k, t ∈ entrance 0 (Metric.sphere 0 (r : ℝ)) w ∧
        ENNReal.ofReal (r : ℝ) ≤ radius (subtree w.val t) := by
  obtain ⟨v, hv, hfar⟩ := radius_witness t (2 * r) (by omega) (by push_cast; exact h)
  push_cast at hfar
  have ht (i : ℕ) : v.take i ++ v.drop i ∈ ordinaryTree t.1 := by simpa using hv
  by_cases hm : m ≤ v.length
  · exact Or.inl ⟨⟨v.take m, by rw [List.length_take, Nat.min_eq_left hm]⟩,
      Descriptive.Tree.mem_of_append (ht m)⟩
  obtain ⟨k, hk, he, hprev⟩ := sphere_prefix t.2 v r hr (by linarith)
  let w : Generation k := ⟨v.take k, by rw [List.length_take, Nat.min_eq_left hk]⟩
  refine Or.inr ⟨k, by omega, w, ⟨Descriptive.Tree.mem_of_append (ht k), ?_, ?_⟩, ?_⟩
  · rw [linePath_last]
    exact he
  · intro i
    change dist (position 0 t.2 ((v.take k).take i)) 0 ≠ (r : ℝ)
    rw [List.take_take, Nat.min_eq_left i.isLt.le]
    exact (hprev _ i.isLt).ne
  · exact subtree_radius t _ _ _ he (ht k) (by simpa [w] using hfar)

end Geometry

/-- The two alternatives are survival to generation m or a first entrant by
that generation whose descendants reach displacement at least r. -/
theorem radius_double_le (p : CriticalOffspring) (r : ℕ) (hr : 0 < r) (m : ℕ) :
    law p d {t | ENNReal.ofReal (2 * (r : ℝ)) ≤ radius t} ≤
      ordinaryLaw p (ordinaryReachesHeight m) +
      hitBy (0 : Site d) (Metric.sphere 0 (r : ℝ)) m *
        law p d {t | ENNReal.ofReal (r : ℝ) ≤ radius t} := by
  let A := Metric.sphere (0 : Site d) (r : ℝ)
  let B := {t : Sample d | ENNReal.ofReal (r : ℝ) ≤ radius t}
  let S : Set (Sample d) := Prod.fst ⁻¹' ordinaryReachesHeight m
  have hS₀ : MeasurableSet (ordinaryReachesHeight m) := by
    rw [ordinaryReachesHeight, Set.ofPred_exists]
    exact .iUnion fun w ↦ measurableSet_mem_ordinaryTree w.val
  have hS : MeasurableSet S := measurable_fst hS₀
  have hB : MeasurableSet B := measurableSet_le measurable_const measurable_radius
  have h₂ : MeasurableSet {t : Sample d | ENNReal.ofReal (2 * (r : ℝ)) ≤ radius t} :=
    measurableSet_le measurable_const measurable_radius
  have hprob : law p d S = ordinaryLaw p (ordinaryReachesHeight m) :=
    (show MeasurePreserving Prod.fst (law p d) (ordinaryLaw p) from
      measurePreserving_fst).measure_preimage hS₀.nullMeasurableSet
  rw [← hprob, ← markedEntrantsBy_mean p 0 A m B hB,
    ← lintegral_indicator_one hS, ← lintegral_add_left (measurable_one.indicator hS),
    ← lintegral_indicator_one h₂]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ {s : Sample d | ENNReal.ofReal (2 * (r : ℝ)) ≤ radius s}
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    rcases large_radius_cases t r hr m ht with h | ⟨k, hk, w, hw, hsub⟩
    · exact le_add_right (by rw [Set.indicator_of_mem (show t ∈ S from h), Pi.one_apply])
    · have hmark : t ∈ entrance 0 A w ∩ subtree w.val ⁻¹' B := ⟨hw, hsub⟩
      apply le_add_left
      unfold markedEntrantsBy
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      refine le_trans ?_ (ENNReal.le_tsum w)
      rw [Set.indicator_of_mem hmark, Pi.one_apply]
  · rw [Set.indicator_of_notMem ht]
    exact bot_le

/-! ### The inverse-square bound on dyadic scales and real radii -/

def tail (p : CriticalOffspring) (d : ℕ) [NeZero d] (r : ℝ) : ℝ :=
  (law p d {t | ENNReal.ofReal r ≤ radius t}).toReal

private theorem tail_double (p : CriticalOffspring) {C : ℝ} (hC : 0 < C)
    (hs : ∀ n : ℕ, ordinaryLaw p (ordinaryReachesHeight n) ≤ ENNReal.ofReal (C / (1 + (n : ℝ))))
    (r : ℕ) (hr : 0 < r) :
    tail p d (2 * (r : ℝ)) ≤ 8 * C / (r : ℝ)^2 + tail p d r / 8 := by
  let m := ⌊(r : ℝ)^2 / 8⌋₊
  have hm : (m : ℝ) ≤ (r : ℝ)^2 / 8 := Nat.floor_le (by positivity)
  have hm' : (r : ℝ)^2 / 8 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq : (ordinaryLaw p (ordinaryReachesHeight m)).toReal ≤ 8 * C / (r : ℝ)^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs m)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    refine h.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    linarith only [mul_lt_mul_of_pos_left hm' hC]
  let P := hitBy (0 : Site d) (Metric.sphere 0 (r : ℝ)) m
  have hP : P.toReal ≤ 1 / 8 := by
    apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ)^2 by positivity)
    exact ((hitBy_sphere_le (d := d) r m).trans hm).trans_eq (by ring)
  have hfin : P ≠ ∞ := measure_ne_top (walkPathLaw (0 : Site d) m) _
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.mul_ne_top hfin (measure_ne_top _ _)⟩)
    (radius_double_le (d := d) p r hr m)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top hfin (measure_ne_top _ _)),
    ENNReal.toReal_mul] at h
  refine h.trans (add_le_add hq ?_)
  exact (mul_le_mul_of_nonneg_right hP ENNReal.toReal_nonneg).trans_eq (by unfold tail; ring)

private theorem tail_dyadic (p : CriticalOffspring) {C : ℝ} (hC : 0 < C)
    (hs : ∀ n : ℕ, ordinaryLaw p (ordinaryReachesHeight n) ≤ ENNReal.ofReal (C / (1 + (n : ℝ))))
    (n : ℕ) : tail p d (2^n) ≤ (64 * C + 1) / (2^n : ℝ)^2 := by
  induction n with
  | zero =>
    have h : tail p d 1 ≤ 1 := measureReal_le_one
    rw [pow_zero, one_pow, div_one]
    linarith
  | succ n ih =>
    have h := tail_double (d := d) p hC hs (2^n) (by positivity)
    push_cast at h
    rw [pow_succ']
    refine h.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right ih (by norm_num))).trans ?_)
    have hr : 0 < (2 : ℝ)^n := by positivity
    generalize (2 : ℝ)^n = R at hr ⊢
    field_simp
    linarith

/-- Lemma 2.2. A common constant works for every generation, including zero,
and every real radius at least one, in each positive dimension. -/
theorem survival_radius (p : CriticalOffspring) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, ordinaryLaw p (ordinaryReachesHeight n) ≤
        ENNReal.ofReal (C / (1 + (n : ℝ)))) ∧
      ∀ r : ℝ, 1 ≤ r → law p d {t | ENNReal.ofReal r ≤ radius t} ≤
        ENNReal.ofReal (C / r^2) := by
  obtain ⟨C, hC, hs⟩ := ordinarySurvival_le p
  refine ⟨4 * (64 * C + 1), by positivity, ?_, ?_⟩
  · intro n
    exact (hs n).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  intro r hr
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near hr (show (1 : ℝ) < 2 by norm_num)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  calc
    _ ≤ law p d {t | ENNReal.ofReal (2^n) ≤ radius t} :=
      measure_mono fun _ ht ↦ (ENNReal.ofReal_le_ofReal hl).trans ht
    _ = ENNReal.ofReal (tail p d (2^n)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (tail_dyadic p hC hs n).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ'] at hu
      have hsq := pow_le_pow_left₀ hr₀.le hu.le 2
      linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 64 * C + 1 by positivity)]

end BRW.Ord
