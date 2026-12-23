module

public import BRW.Tree
public import Mathlib.Data.Nat.Find
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-! The bushes in §1.4 partition the Kesten tree. The conditional law of the
continuing child is uniform on the ordered children in a family of given size. -/

noncomputable section

namespace BRW

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem spine_prefix (ω : KestenSample) {i j : ℕ} (h : i ≤ j) : spine ω i <+: spine ω j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step h ih => exact ih.trans (List.prefix_append _ _)

@[simp] theorem spine_mem_bush (ω : KestenSample) (n : ℕ) : spine ω n ∈ bush ω n := by
  refine ⟨spine_mem_kestenTree ω n, List.prefix_refl _, ?_⟩
  intro h
  simpa using h.length_le

/-- The index is the depth of the particle's last spine ancestor. -/
theorem existsUnique_bush (ω : KestenSample) {w : List ℕ} (hw : w ∈ kestenTree ω) :
    ∃! n : ℕ, w ∈ bush ω n := by
  classical
  let P := fun n : ℕ ↦ spine ω n <+: w
  let k := Nat.findGreatest P w.length
  have hk : P k := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) List.nil_prefix
  have hdepth {n : ℕ} (hn : P n) : n ≤ w.length := by simpa using hn.length_le
  have hmax {n : ℕ} (hn : P n) : n ≤ k := Nat.le_findGreatest (hdepth hn) hn
  refine ⟨k, ⟨hw, hk, fun h ↦ (Nat.not_succ_le_self k) (hmax h)⟩, ?_⟩
  intro n hn
  apply le_antisymm (hmax hn.2.1)
  by_contra! h
  exact hn.2.2 ((spine_prefix ω (Nat.succ_le_of_lt h)).trans hk)

private theorem not_spine_prefix_at_side_child (ω : KestenSample) (n j : ℕ)
    (hj : j ≠ (ω.1 n).2.val) (w : List ℕ) :
    ¬ spine ω (n+1) <+: spine ω n ++ j :: w := by
  intro h
  change spine ω n ++ [(ω.1 n).2.val] <+: spine ω n ++ j :: w at h
  exact hj ((List.singleton_prefix_cons_iff.mp ((List.prefix_append_right_inj _).mp h)).symm)

/-- The residual tree of every actual side child is the ordinary tree formed
from its own descendant coordinates of the independent ordinary field. -/
theorem side_child_ordinaryTree (ω : KestenSample) (n j : ℕ) (hsize : j < (ω.1 n).1)
    (hmark : j ≠ (ω.1 n).2.val) (w : List ℕ) :
    spine ω n ++ j :: w ∈ kestenTree ω ↔
      w ∈ ordinaryTree (fun t ↦ ω.2 (spine ω n ++ j :: t)) := by
  have hoff (t : List ℕ) :
      kestenDegree ω (spine ω n ++ j :: t) = ω.2 (spine ω n ++ j :: t) := by
    apply ite_eq_right
    intro he
    have hlen : n+1 ≤ (spine ω n ++ j :: t).length := by simp
    apply not_spine_prefix_at_side_child ω n j hmark t
    conv_rhs => rw [he]
    exact spine_prefix ω hlen
  induction w using List.reverseRecOn with
  | nil =>
    apply iff_of_true _ (root_mem_ordinaryTree _)
    apply (child_mem_ordinaryTree _ _ _).mpr
    exact ⟨spine_mem_kestenTree ω n, by simpa [kestenDegree] using hsize⟩
  | append_singleton t k ih =>
    change (spine ω n ++ j :: (t ++ [k])) ∈ ordinaryTree (kestenDegree ω) ↔ _
    rw [← List.cons_append, ← List.append_assoc, child_mem_ordinaryTree, child_mem_ordinaryTree,
      hoff]
    exact and_congr_left fun _ ↦ ih

/-- All noncontinuing children at all spine levels. -/
abbrev SideChild (ω : KestenSample) :=
  (n : ℕ) × {j : Fin (ω.1 n).1 // j.val ≠ (ω.1 n).2.val}

/-- For every fixed spine marking, the ordinary fields that supply *all* its
side children have joint product law. A descendant coordinate is used once
because descendants of distinct side children have distinct addresses. -/
theorem ordinaryLaw_sideFields (p : CriticalOffspring) (ω : KestenSample) :
    (ordinaryLaw p).map (fun c (s : SideChild ω) w ↦ c (spine ω s.1 ++ s.2.val.val :: w)) =
      BranchingProcess.fieldMeasure (ι := SideChild ω) (ordinaryLaw p) := by
  let a := fun q : SideChild ω × List ℕ ↦ spine ω q.1.1 ++ q.1.2.val.val :: q.2
  have ha : Function.Injective a := by
    rintro ⟨⟨n, j⟩, t⟩ ⟨⟨m, k⟩, u⟩ h
    change spine ω n ++ j.val.val :: t = spine ω m ++ k.val.val :: u at h
    have hnm : n = m := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · exfalso
        apply not_spine_prefix_at_side_child ω n j.val j.property t
        rw [h]
        exact (spine_prefix ω (Nat.succ_le_of_lt hlt)).trans (List.prefix_append _ _)
      · exact heq
      · exfalso
        apply not_spine_prefix_at_side_child ω m k.val k.property u
        rw [← h]
        exact (spine_prefix ω (Nat.succ_le_of_lt hgt)).trans (List.prefix_append _ _)
    subst m
    obtain ⟨hj, rfl⟩ : j.val.val = k.val.val ∧ t = u := by simpa using h
    have : j = k := Subtype.ext (Fin.ext hj)
    subst k
    rfl
  have hm : MeasurePreserving (fun c : OffspringField ↦ fun q ↦ c (a q))
      (ordinaryLaw p) (BranchingProcess.fieldMeasure (ι := SideChild ω × List ℕ) p.μ.toMeasure) :=
    ⟨Measurable.of_eval (fun q ↦ measurable_pi_apply (a q)),
      Measure.map_infinitePi_infinitePi_of_inj ha⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry (SideChild ω) (List ℕ) ℕ)
      (BranchingProcess.fieldMeasure (ι := SideChild ω × List ℕ) p.μ.toMeasure)
      (BranchingProcess.fieldMeasure (ι := SideChild ω) (ordinaryLaw p)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, Measure.infinitePi_map_curry (fun _ _ ↦ p.μ.toMeasure)⟩
  exact (hc.comp hm).map_eq

theorem CriticalOffspring.marked_size_mass (p : CriticalOffspring) (k : ℕ) :
    p.markedLaw.toMeasure {m : MarkedFamily | m.1 = k} = (k : ℝ≥0∞) * p.μ k := by
  change p.markedLaw.toMeasure ((fun m : MarkedFamily ↦ m.1) ⁻¹' {k}) = _
  rw [← PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (MeasurableSet.singleton _),
    p.markedLaw_size, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rfl

/-- Given a family of size `k` of positive probability, the probability of
any one of its `k` possible continuing children is `1/k`. -/
theorem CriticalOffspring.mark_uniform_given_size (p : CriticalOffspring) {k : ℕ}
    (j : Fin k) (hk : p.μ k ≠ 0) :
    ProbabilityTheory.cond p.markedLaw.toMeasure {m : MarkedFamily | m.1 = k}
      {((⟨k,j⟩ : (n : ℕ) × Fin n) : MarkedFamily)} = (k : ℝ≥0∞)⁻¹ := by
  let a : MarkedFamily := ⟨k, j⟩
  change ProbabilityTheory.cond _ _ {a} = _
  rw [cond_apply' (MeasurableSet.singleton a), Set.inter_singleton_of_mem (by rfl),
    p.marked_size_mass, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change ((k : ℝ≥0∞) * p.μ k)⁻¹ * p.μ k = _
  rw [ENNReal.mul_inv (Or.inr (p.μ.apply_ne_top k)) (Or.inr hk),
    mul_assoc, ENNReal.inv_mul_cancel hk (p.μ.apply_ne_top k), mul_one]

end BRW
