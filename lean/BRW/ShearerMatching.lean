module

public import BRW.MatchingPolynomial
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The finite completed matching law of §3.1. An atom with k pairs has weight
q^k F(q,a-k,b-k). Partitioning by the partner of a fresh left terminal
evaluates the mass of every cylinder. The formula concerns the law before
conditioning on the true pairs. -/

noncomputable section
open scoped BigOperators Classical

namespace BRW.Shearer

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Distinct pairs have different terminals at both ends of the bond. -/
def IsMatching (m : Finset (α × β)) : Prop :=
  Set.InjOn Prod.fst (m : Set (α × β)) ∧ Set.InjOn Prod.snd (m : Set (α × β))

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem empty_isMatching : IsMatching (∅ : Finset (α × β)) := by
  simp [IsMatching]

abbrev Outcome (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :=
  {s : Finset (α × β) // IsMatching s}

private abbrev rows (m : Finset (α × β)) := m.image Prod.fst
private abbrev cols (m : Finset (α × β)) := m.image Prod.snd

private theorem injOn_insert_fresh {E γ : Type*} [DecidableEq E] [DecidableEq γ]
    {m : Finset E} {w : E} (f : E → γ) (hf : Set.InjOn f (m : Set E))
    (h : f w ∉ m.image f) : Set.InjOn f ((insert w m : Finset E) : Set E) := by
  intro u hu v hv huv
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rfl
  · exact False.elim (h (huv.symm ▸ Finset.mem_image_of_mem f hv))
  · exact False.elim (h (huv ▸ Finset.mem_image_of_mem f hu))
  · exact hf hu hv huv

omit [Fintype α] [Fintype β] in
private theorem insert_matching {m : Finset (α × β)} (hm : IsMatching m)
    {x : α} {y : β} (hx : x ∉ rows m) (hy : y ∉ cols m) :
    IsMatching (insert (x,y) m) :=
  ⟨injOn_insert_fresh Prod.fst hm.1 hx, injOn_insert_fresh Prod.snd hm.2 hy⟩
def atom (q : ℝ) (s : Finset (α × β)) : ℝ :=
  q ^ s.card * F q (Fintype.card α - s.card) (Fintype.card β - s.card)

private def agrees (m : Finset (α × β)) (D : Finset α) (s : Finset (α × β)) : Prop :=
  m ⊆ s ∧ ∀ e ∈ s, e.1 ∉ D

private def cylinder (q : ℝ) (m : Finset (α × β)) (D : Finset α) : ℝ :=
  ∑ s : Outcome α β, if agrees m D s.val then atom q s.val else 0

private theorem split_cylinder (q : ℝ) (m : Finset (α × β)) (D : Finset α)
    (x : α) (hx : x ∉ rows m) :
    cylinder q m D = cylinder q m (insert x D) +
      ∑ y ∈ (cols m)ᶜ, cylinder q (insert (x,y) m) D := by
  unfold cylinder
  rw [Finset.sum_comm (s := (cols m)ᶜ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hadd (y : β) : agrees (insert (x,y) m) D s.val ↔ agrees m D s.val ∧ (x,y) ∈ s.val := by
    simp only [agrees, Finset.insert_subset_iff]; tauto
  have hskip : agrees m (insert x D) s.val ↔ agrees m D s.val ∧ x ∉ rows s.val := by
    simp only [agrees, Finset.mem_insert, Finset.mem_image, not_exists, not_and]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, fun e he hd => h' e he (Or.inr hd)⟩, fun e he hx' => h' e he (Or.inl hx')⟩
    · rintro ⟨⟨h, h'⟩, hx'⟩
      exact ⟨h, fun e he hd => hd.elim (hx' e he) (h' e he)⟩
  simp_rw [hadd]
  rw [hskip]
  by_cases hs : agrees m D s.val
  · by_cases hrow : x ∈ rows s.val
    · obtain ⟨⟨u,y⟩, he, rfl⟩ := Finset.mem_image.mp hrow
      have hy : y ∈ (cols m)ᶜ := by
        rw [Finset.mem_compl]
        intro hym
        obtain ⟨v,hv,hvy⟩ := Finset.mem_image.mp hym
        have hvu : v = (u,y) := s.property.2 (hs.1 hv) he hvy
        exact hx (Finset.mem_image_of_mem Prod.fst (hvu ▸ hv))
      have uniq (z : β) : (u,z) ∈ s.val ↔ z = y := by
        constructor
        · intro hz
          exact congrArg Prod.snd (s.property.1 hz he rfl)
        · rintro rfl; exact he
      simp [hs, hrow, uniq, hy]
    · have hz (y : β) : (x,y) ∉ s.val := fun he => hrow (Finset.mem_image_of_mem Prod.fst he)
      simp [hs, hrow, hz]
  · simp [hs]

private theorem cylinder_full (q : ℝ) {m : Finset (α × β)} (hm : IsMatching m)
    {D : Finset α} (hdis : Disjoint D (rows m))
    (hfull : D ∪ rows m = Finset.univ) :
    cylinder q m D = q ^ m.card * F q D.card (Fintype.card β - m.card) := by
  have hu : D.card + m.card = Fintype.card α := by
    rw [← Finset.card_image_of_injOn hm.1, ← Finset.card_union_of_disjoint hdis, hfull, Finset.card_univ]
  have heq (s : Outcome α β) : agrees m D s.val ↔ s = ⟨m,hm⟩ := by
    constructor
    · intro hs
      apply Subtype.ext
      exact Finset.Subset.antisymm (fun e he => by
        have hrow : e.1 ∈ D ∪ rows m := by simp [hfull]
        rcases Finset.mem_union.mp hrow with hd | hr
        · exact False.elim (hs.2 e he hd)
        · obtain ⟨u,hu',hr'⟩ := Finset.mem_image.mp hr
          have hue : u = e := s.property.1 (hs.1 hu') he hr'
          exact hue ▸ hu') hs.1
    · rintro rfl
      exact ⟨Finset.Subset.rfl, fun e he hd => Finset.disjoint_left.mp hdis hd (Finset.mem_image_of_mem _ he)⟩
  have hd : Fintype.card α - m.card = D.card := by omega
  simp [cylinder, heq, atom, hd]

private theorem cylinder_formula (q : ℝ) (n : ℕ) (m : Finset (α × β)) (D : Finset α)
    (hm : IsMatching m) (hdis : Disjoint D (rows m))
    (hn : Fintype.card α - (D.card + m.card) = n) :
    cylinder q m D = q ^ m.card * F q D.card (Fintype.card β - m.card) := by
  induction n using Nat.strong_induction_on generalizing m D with
  | h n ih =>
    by_cases hfull : D ∪ rows m = Finset.univ
    · exact cylinder_full q hm hdis hfull
    have hmissing : ∃ x, x ∉ D ∪ rows m := by
      by_contra! hn
      exact hfull (Finset.eq_univ_of_forall hn)
    obtain ⟨x,hx⟩ := hmissing
    have hxD : x ∉ D := fun h => hx (Finset.mem_union_left _ h)
    have hxm : x ∉ rows m := fun h => hx (Finset.mem_union_right _ h)
    have hdis' : Disjoint (insert x D) (rows m) := by
      rw [Finset.disjoint_left] at hdis ⊢
      intro a ha har; rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hxm har
      · exact hdis ha har
    have hcardL := Finset.card_image_of_injOn hm.1
    have hcardR := Finset.card_image_of_injOn hm.2
    have hnlt : (D ∪ rows m).card < Fintype.card α := by
      apply Finset.card_lt_card
      exact Finset.ssubset_univ_iff.mpr hfull
    rw [Finset.card_union_of_disjoint hdis, hcardL] at hnlt
    have hltD : Fintype.card α - ((insert x D).card + m.card) < n := by
      rw [Finset.card_insert_of_notMem hxD]; omega
    rw [split_cylinder q m D x hxm, ih _ hltD m (insert x D) hm hdis' rfl,
      Finset.card_insert_of_notMem hxD]
    have hsum : ∀ y ∈ (cols m)ᶜ, cylinder q (insert (x,y) m) D =
        q ^ (m.card + 1) * F q D.card ((Fintype.card β - m.card) - 1) := by
      intro y hy
      have hxy : (x,y) ∉ m := fun he => hxm (Finset.mem_image_of_mem _ he)
      have hdis₂ : Disjoint D (rows (insert (x,y) m)) := by
        rw [rows, Finset.image_insert]
        exact Finset.disjoint_right.mpr (fun a ha hd => by
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hxD hd
          · exact Finset.disjoint_left.mp hdis hd ha)
      have hlt : Fintype.card α - (D.card + (insert (x,y) m).card) < n := by
        rw [Finset.card_insert_of_notMem hxy]; omega
      rw [ih _ hlt _ D (insert_matching hm hxm (Finset.mem_compl.mp hy)) hdis₂ rfl,
        Finset.card_insert_of_notMem hxy]
      congr 2
    rw [Finset.sum_congr rfl hsum]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, hcardR,
      F_succ_left, pow_succ]
    ring

/-- The finite sum over all extensions of a prescribed matching. -/
theorem sum_containing (q : ℝ) (m : Finset (α × β)) (hm : IsMatching m) :
    (∑ s : Outcome α β, if m ⊆ s.val then atom q s.val else 0) = q ^ m.card := by
  simpa [cylinder, agrees] using cylinder_formula q _ m ∅ hm (by simp) rfl

end BRW.Shearer
