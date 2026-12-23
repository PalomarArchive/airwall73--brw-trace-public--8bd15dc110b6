module

public import BRW.ProofContactsGrowLinearly
public import BRW.RecurrenceKestenEnds

@[expose] public section

/-! Dec23 §1.1. Specify an ordered finite tree through level j by the
offspring numbers of its parents of depth strictly below j. The template
may be any field, including one whose cylinder has probability zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged.Tree

abbrev Word := List ℕ

def tips (a : OffspringField) : ℕ → Finset Word
  | 0 => {[]}
  | j+1 => (tips a j).biUnion fun w ↦ (range (a w)).image fun i ↦ w ++ [i]

def parents (a : OffspringField) (j : ℕ) : Finset Word :=
  (range j).biUnion (tips a)

def config (a : OffspringField) (j : ℕ) : Set OffspringField :=
  Set.pi (↑(parents a j)) fun w ↦ {a w}

variable {a b : OffspringField} {w : Word} {j : ℕ}

@[simp] theorem mem_tips : w ∈ tips a j ↔ w.length = j ∧ w ∈ ordinaryTree a := by
  induction j generalizing w with
  | zero => simp [tips]; rintro rfl; simp
  | succ j ih =>
    rw [tips, mem_biUnion]
    constructor
    · rintro ⟨u, hu, hw⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      have ⟨hl, hm⟩ := ih.mp hu
      exact ⟨by simp [hl], (child_mem_ordinaryTree a u i).mpr ⟨hm, mem_range.mp hi⟩⟩
    · induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton u i _ =>
        rw [child_mem_ordinaryTree]
        rintro ⟨hl,hu,hi⟩
        exact ⟨u, ih.mpr ⟨by simpa using hl, hu⟩, mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩

@[simp] theorem mem_parents :
    w ∈ parents a j ↔ w.length < j ∧ w ∈ ordinaryTree a := by
  simp [parents]

theorem mem_config :
    b ∈ config a j ↔ ∀ w ∈ parents a j, b w = a w := Iff.rfl

theorem measurable_config (a : OffspringField) (j : ℕ) : MeasurableSet (config a j) :=
  .pi (parents a j).countable_toSet (fun _ _ ↦ measurableSet_singleton _)

theorem config_mass (p : CriticalOffspring) (a : OffspringField) (j : ℕ) :
    ordinaryLaw p (config a j) = ∏ w ∈ parents a j, p.μ (a w) := by
  rw [config, ordinaryLaw, BranchingProcess.fieldMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  exact prod_congr rfl fun _ _ ↦ PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem agrees (hb : b ∈ config a j) (hw : w.length ≤ j) :
    w ∈ ordinaryTree b ↔ w ∈ ordinaryTree a := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    simp only [List.length_append, List.length_singleton] at hw
    rw [child_mem_ordinaryTree, child_mem_ordinaryTree, ih (by omega)]
    exact and_congr_right fun hu ↦ by
      rw [mem_config.mp hb u (mem_parents.mpr ⟨by omega,hu⟩)]

theorem config_iff :
    b ∈ config a j ↔ ∀ w : Word, w.length ≤ j → (w ∈ ordinaryTree b ↔ w ∈ ordinaryTree a) := by
  refine ⟨fun h _ hw ↦ agrees h hw, fun h ↦ mem_config.mpr fun w hw ↦ ?_⟩
  obtain ⟨hl,hu⟩ := mem_parents.mp hw
  have hm := (h w hl.le).mpr hu
  have hh (i : ℕ) : i < b w ↔ i < a w := by
    have hi := h (w ++ [i]) (by simpa using hl)
    simpa only [child_mem_ordinaryTree, hu, hm, true_and] using hi
  have h₁ := hh (a w)
  have h₂ := hh (b w)
  omega

theorem append_mem (a : OffspringField) (u v : Word) :
    u ++ v ∈ ordinaryTree a ↔ u ∈ ordinaryTree a ∧
      v ∈ ordinaryTree (fun t ↦ a (u ++ t)) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [← List.append_assoc, child_mem_ordinaryTree, child_mem_ordinaryTree, ih, and_assoc]

theorem reaches_after (n : ℕ) (hb : b ∈ config a j) :
    b ∈ ordinaryReachesHeight (j+n) ↔
      ∃ u : ↥(tips a j), (fun v ↦ b (u.val ++ v)) ∈ ordinaryReachesHeight n := by
  constructor
  · rintro ⟨⟨v,hv⟩,hm⟩
    have he : v.take j ++ v.drop j ∈ ordinaryTree b := by simpa using hm
    obtain ⟨hu,ht⟩ := (append_mem b _ _).mp he
    have hl : (v.take j).length = j := by simp [hv]
    exact ⟨⟨v.take j,mem_tips.mpr ⟨hl,(agrees hb hl.le).mp hu⟩⟩,
      ⟨v.drop j,by simp [hv]⟩,ht⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,ht⟩
    obtain ⟨hl,hm⟩ := mem_tips.mp hu
    exact ⟨⟨u ++ v,by simp [hl,hv]⟩,(append_mem b u v).mpr ⟨(agrees hb hl.le).mpr hm,ht⟩⟩

/-- A rooted ray is an infinite chain of successive children. -/
def RootRay (g : KestenSample) (v : ℕ → Word) : Prop :=
  v 0 = [] ∧ (∀ i, v i ∈ kestenTree g) ∧ ∀ i, ∃ m : ℕ, v (i+1) = v i ++ [m]

theorem unique_ray (p : CriticalOffspring) :
    ∀ᵐ g ∂kestenLaw p, ∃! v : ℕ → Word, RootRay g v := by
  filter_upwards [Recurrence.kesten_bushes_finite_ae p] with g h
  refine ⟨spine g, ⟨rfl,spine_mem_kestenTree g,fun i ↦ ⟨_,rfl⟩⟩,?_⟩
  rintro v ⟨h0,hv,hs⟩
  have hl (n : ℕ) : (v n).length = n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      obtain ⟨m,hh⟩ := hs n
      simp [hh,ih]
  have hp (i k : ℕ) (hik : i ≤ k) : v i <+: v k := by
    induction hik with
    | refl => exact List.prefix_refl _
    | @step m h' ih =>
      obtain ⟨_,he⟩ := hs m
      rw [he]
      exact ih.trans (List.prefix_append _ _)
  funext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_contra hn
    have he (k : ℕ) : v (n+1+k) ∈ bush g n := by
      refine ⟨hv _,ih ▸ hp n _ (by omega),fun h' ↦ hn ?_⟩
      have hu := hp (n+1) (n+1+k) (by omega)
      have h₁ := List.prefix_iff_eq_take.mp hu
      have h₂ := List.prefix_iff_eq_take.mp h'
      rw [hl] at h₁
      rw [length_spine] at h₂
      exact h₁.trans h₂.symm
    have hinj : Function.Injective (fun k ↦ v (n+1+k)) := by
      intro u t hut
      have hc := congrArg List.length hut
      simp only [hl] at hc
      omega
    exact (Set.infinite_range_of_injective hinj)
      ((h n).subset (Set.range_subset_iff.mpr he))

end BRW.Merged.Tree
