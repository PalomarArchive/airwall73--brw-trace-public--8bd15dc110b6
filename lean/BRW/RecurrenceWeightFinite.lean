module

public import BRW.RecurrenceColonyWeights

@[expose] public section

/-! A uniform bound on the plane configuration sum. Independent fair tags
distinguish internal children from exits, and independent uniform exit
labels make the configuration cylinders disjoint. Each tag has mass at
least the prescribed lattice step probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory LatticeProb Finset
open scoped ENNReal Classical

namespace BRW.Colonies
namespace WeightCylinder

variable {d : ℕ} [NeZero d] {k e : ℕ} {I : Finset ℕ} {dir : ℕ → Dir d}
abbrev Code (k : ℕ) (I : Finset ℕ) (dir : ℕ → Dir d) (e : ℕ) :=
  {c : PlaneColonyCode // c.Valid k I dir e}

variable (c : Code k I dir e)

private abbrev childAddr (s : c.val.Slot) := s.1.val ++ [s.2.val]

private theorem childAddr_injective : Function.Injective (childAddr c) := by
  rintro ⟨⟨u,hu⟩,⟨j,hj⟩⟩ ⟨⟨v,hv⟩,⟨l,hl⟩⟩ h
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp h
  rfl

private def exitSlot (i : I.erase e) : c.val.Slot := (c.property.distinct_exits i i.property).exists.choose

private theorem exitSlot_spec (i : I.erase e) : c.val.slotLabel (exitSlot c i) = some i.val :=
  (c.property.distinct_exits i i.property).exists.choose_spec

private theorem exitSlot_eq (i : I.erase e) (s : c.val.Slot) (h : c.val.slotLabel s = some i.val) :
    exitSlot c i = s := (c.property.distinct_exits i i.property).unique (exitSlot_spec c i) h

private theorem exitSlot_injective : Function.Injective (exitSlot c) := by
  intro i j h
  exact Subtype.ext (Option.some.inj ((exitSlot_spec c i).symm.trans
    ((congrArg c.val.slotLabel h).trans (exitSlot_spec c j))))

private theorem inside_iff (s : c.val.Slot) : childAddr c s ∈ c.val.1 ↔ c.val.slotLabel s = none := by
  rw [childAddr, c.property.internal_children]
  simp [PlaneColonyCode.slotLabel]

private def target (s : c.val.Slot) : ↑(c.val.1.erase []) ⊕ ↑(I.erase e) :=
  match h : c.val.slotLabel s with
  | none => .inl ⟨childAddr c s, mem_erase.mpr ⟨by simp [childAddr], (inside_iff c s).mpr h⟩⟩
  | some i => .inr ⟨i,c.property.allowed_exits s i h⟩

private theorem target_injective : Function.Injective (target c) := by
  intro s t he
  unfold target at he
  split at he <;> split at he
  · exact childAddr_injective c (congrArg Subtype.val (Sum.inl.inj he))
  · contradiction
  · contradiction
  · rename_i i hi j hj
    have h := congrArg Subtype.val (Sum.inr.inj he)
    dsimp at h
    subst j
    let a : I.erase e := ⟨i,c.property.allowed_exits s i hi⟩
    exact (exitSlot_eq c a s hi).symm.trans (exitSlot_eq c a t hj)

private theorem target_surjective : Function.Surjective (target c) := by
  rintro (u | i)
  · obtain ⟨w, hw⟩ := u
    induction w using List.reverseRecOn with
    | nil => exact False.elim ((mem_erase.mp hw).1 rfl)
    | append_singleton w j _ =>
      have hchild := (mem_erase.mp hw).2
      have hp : w ∈ c.val.1 := by
        simpa using c.property.parent_mem ⟨_,hchild⟩ (by simp)
      have h := (c.property.internal_children ⟨w,hp⟩ j).mp hchild
      have hj : j < (c.val.2 ⟨w,hp⟩).2.length := by
        by_contra! hx
        simp [List.getElem?_eq_none hx] at h
      let s : c.val.Slot := ⟨⟨w,hp⟩,⟨j,hj⟩⟩
      have hs : c.val.slotLabel s = none := (inside_iff c s).mp hchild
      refine ⟨s,?_⟩
      unfold target
      split
      · rfl
      · rename_i i heq
        cases hs.symm.trans heq
  · refine ⟨exitSlot c i, ?_⟩
    unfold target
    have hs := exitSlot_spec c i
    split <;> rename_i h
    · simp [h] at hs
    · exact congrArg Sum.inr (Subtype.ext (Option.some.inj (h.symm.trans hs)))

private theorem slot_card : Fintype.card c.val.Slot = c.val.1.card + I.card - 2 := by
  have h := Fintype.card_congr (Equiv.ofBijective (target c) ⟨target_injective c,target_surjective c⟩)
  simp only [Fintype.card_sum,Fintype.card_coe,card_erase_of_mem c.property.root_mem,
    card_erase_of_mem c.property.entrance_mem] at h
  have h₁ := card_pos.mpr (show c.val.1.Nonempty from ⟨_,c.property.root_mem⟩)
  have h₂ := card_pos.mpr (show I.Nonempty from ⟨_,c.property.entrance_mem⟩)
  omega

private def pattern {α β γ : Type*} (f : α → β) (g : α → γ) : Set (β → γ) :=
  {x | ∀ a, x (f a) = g a}

private theorem pattern_measurable {α β γ : Type*} [Countable α] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (f : α → β) (g : α → γ) : MeasurableSet (pattern f g) := by
  simp only [pattern,Set.ofPred_forall]
  refine MeasurableSet.iInter fun a ↦ ?_
  exact (measurable_pi_apply (f a) : Measurable (fun x : β → γ ↦ x (f a)))
    (measurableSet_singleton (g a))

private theorem pattern_mass {α β γ : Type*} [Fintype α] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : Measure γ) [IsProbabilityMeasure μ] (f : α → β) (hf : Function.Injective f) (g : α → γ) :
    BranchingProcess.fieldMeasure μ (pattern f g) = ∏ i, μ {g i} := by
  let S := Set.pi Set.univ (fun i ↦ ({g i} : Set γ))
  have hm : MeasurePreserving (fun x : β → γ ↦ fun i ↦ x (f i))
      (BranchingProcess.fieldMeasure μ) (BranchingProcess.fieldMeasure μ) :=
    ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (f i)), Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have he : pattern f g = (fun x : β → γ ↦ fun i ↦ x (f i)) ⁻¹' S := by ext x; simp [pattern,S]
  rw [he,hm.measure_preimage (MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (g i)).nullMeasurableSet]
  simp [BranchingProcess.fieldMeasure,Measure.infinitePi_eq_pi,Measure.pi_pi]

private abbrev address := List ℕ
private abbrev Field (I : Finset ℕ) :=
  ((address → ℕ) × (address → Bool)) × ((address → Bool) × (address → I))

private def event : Set (Field I) :=
  (pattern Subtype.val (fun u : c.val.1 ↦ (c.val.2 u).2.length) ×ˢ
    pattern Subtype.val (fun u : c.val.1 ↦ (c.val.2 u).1)) ×ˢ
  (pattern (childAddr c) (fun s ↦ (c.val.slotLabel s).isNone) ×ˢ
    pattern (fun i ↦ childAddr c (exitSlot c i)) (fun i : I.erase e ↦ (⟨i.val,mem_of_mem_erase i.property⟩ : I)))

private theorem event_measurable : MeasurableSet (event c) :=
  ((pattern_measurable _ _).prod (pattern_measurable _ _)).prod
    ((pattern_measurable _ _).prod (pattern_measurable _ _))

private def law (p : CriticalOffspring) (I : Finset ℕ) [Nonempty I] : Measure (Field I) :=
  ((BranchingProcess.fieldMeasure p.μ.toMeasure).prod
    (BranchingProcess.fieldMeasure fairCoin.toMeasure)).prod
    ((BranchingProcess.fieldMeasure fairCoin.toMeasure).prod
    (BranchingProcess.fieldMeasure (PMF.uniformOfFintype I).toMeasure))

private instance (p : CriticalOffspring) (I : Finset ℕ) [Nonempty I] : IsProbabilityMeasure (law p I) := by
  unfold law; infer_instance

private theorem weighted_mass_le (p : CriticalOffspring) [Nonempty I] :
    PlaneColonyCode.weight d p I c.val * ((I.card : ℝ≥0∞)⁻¹)^(I.erase e).card ≤ law p I (event c) := by
  simp only [event,law,Measure.prod_prod,pattern_mass _ _ Subtype.val_injective,
    pattern_mass _ _ (childAddr_injective c),
    pattern_mass _ (fun i ↦ childAddr c (exitSlot c i)) ((childAddr_injective c).comp (exitSlot_injective c)),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), fairCoin_apply,
    PMF.uniformOfFintype_apply, prod_const, Fintype.card_coe, slot_card,
    card_univ, PlaneColonyCode.weight]
  have hh : (2*d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    exact_mod_cast (show 2 ≤ 2*d by omega)
  calc
    _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ c.val.1.card * (2 : ℝ≥0∞)⁻¹ ^ (c.val.1.card + I.card - 2) *
          ∏ u : c.val.1, p.μ (c.val.2 u).2.length) * ((I.card : ℝ≥0∞)⁻¹)^(I.erase e).card :=
      mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hh _) _) _) _
    _ = _ := by ac_rfl

private theorem tag_spec {x : Field I} (hx : x ∈ event c) (s : c.val.Slot) :
    x.2.1 (childAddr c s) = (c.val.slotLabel s).isNone := hx.2.1 s

private theorem label_spec {x : Field I} (hx : x ∈ event c) (s : c.val.Slot)
    (i : ℕ) (hi : c.val.slotLabel s = some i) : (x.2.2 (childAddr c s)).val = i := by
  let a : I.erase e := ⟨i,c.property.allowed_exits s i hi⟩
  have h := congrArg Subtype.val (hx.2.2 a)
  simpa only [exitSlot_eq c a s hi] using h

private theorem row_eq {c' : Code k I dir e} {x : Field I} (hx : x ∈ event c)
    (hy : x ∈ event c') (w : address) (h : w ∈ c.val.1) (h' : w ∈ c'.val.1) :
    c.val.2 ⟨w,h⟩ = c'.val.2 ⟨w,h'⟩ := by
  have hlen := (hx.1.1 ⟨w,h⟩).symm.trans (hy.1.1 ⟨w,h'⟩)
  refine Prod.ext ((hx.1.2 ⟨w,h⟩).symm.trans (hy.1.2 ⟨w,h'⟩)) (List.ext_get hlen ?_)
  intro j hj hj'
  let s : c.val.Slot := ⟨⟨w,h⟩,⟨j,hj⟩⟩
  let t : c'.val.Slot := ⟨⟨w,h'⟩,⟨j,hj'⟩⟩
  change c.val.slotLabel s = c'.val.slotLabel t
  have ht := (tag_spec c hx s).symm.trans (tag_spec c' hy t)
  cases hs : c.val.slotLabel s with
  | none =>
    cases hut : c'.val.slotLabel t <;> simp_all
  | some i =>
    cases hut : c'.val.slotLabel t with
    | none => simp_all
    | some j =>
      exact congrArg some ((label_spec c hx s i hs).symm.trans (label_spec c' hy t j hut))

private theorem determined {c' : Code k I dir e} {x : Field I}
    (hx : x ∈ event c) (hy : x ∈ event c') : c = c' := by
  have hset : c.val.1 = c'.val.1 := by
    ext w
    induction w using List.reverseRecOn with
    | nil => simp only [c.property.root_mem, c'.property.root_mem]
    | append_singleton w j ih =>
      by_cases hw : w ∈ c.val.1
      · have hv := ih.mp hw
        rw [c.property.internal_children ⟨w,hw⟩, c'.property.internal_children ⟨w,hv⟩,
          row_eq c hx hy w hw hv]
      · have hv := mt ih.mpr hw
        have hn (a : Code k I dir e) (hp : w ∉ a.val.1) : w ++ [j] ∉ a.val.1 := by
          intro h
          exact hp (by simpa using a.property.parent_mem ⟨_,h⟩ (by simp))
        simp [hn c hw,hn c' hv]
  have hrow := row_eq c hx hy
  rcases c with ⟨⟨s,f⟩,hs⟩
  rcases c' with ⟨⟨t,g⟩,ht⟩
  change s = t at hset
  subst t
  apply Subtype.ext
  apply congrArg (Sigma.mk s)
  funext w
  exact hrow w.val w.property w.property

theorem weightAtEntrance_ne_top (p : CriticalOffspring) (hI : I.Nonempty) :
    weightAtEntrance p k I dir e ≠ ∞ := by
  let _ : Nonempty I := hI.to_subtype
  have hdis : Pairwise (fun c c' : Code k I dir e ↦ Disjoint (event c) (event c')) := by
    intro c c' hn
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hn (determined c ha hb)
  have hsum : weightAtEntrance p k I dir e * ((I.card : ℝ≥0∞)⁻¹)^(I.erase e).card ≤ 1 := by
    rw [weightAtEntrance, ← ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum (fun c ↦ weighted_mass_le c p)).trans ?_
    rw [← measure_iUnion hdis event_measurable]
    exact prob_le_one
  intro ht
  have hq : ((I.card : ℝ≥0∞)⁻¹)^(I.erase e).card ≠ 0 :=
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) _).ne'
  simp [ht,hq] at hsum

end WeightCylinder

theorem colonyWeight_ne_top {d : ℕ} [NeZero d] (p : CriticalOffspring) (k : ℕ) (I : Finset ℕ)
    (dir : ℕ → Dir d) : colonyWeight p k I dir ≠ ∞ := by
  by_cases h : I.Nonempty
  · rw [colonyWeight,dite_eq_left h]
    exact WeightCylinder.weightAtEntrance_ne_top p h
  · simp [colonyWeight,h]

end BRW.Colonies
