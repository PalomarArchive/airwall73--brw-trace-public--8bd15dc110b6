module

public import BRW.StarTerminals
public import Mathlib.Order.PiLex

@[expose] public section

/-! The two classes of the finite bipartite matching problem on a spatial
bond. The first endpoint is the lexicographically smaller lattice point as
in §1.1. No genealogical order enters this choice. -/

noncomputable section

namespace BRW

open LatticeProb

variable {d : ℕ}

def bondEnds (b : Sym2 (Site d)) : Site d × Site d :=
  if (toLex b.out.1 : Lex (Fin d → ℤ)) ≤ toLex b.out.2 then b.out else b.out.swap

theorem bondEnds_mk (b : Sym2 (Site d)) : s((bondEnds b).1, (bondEnds b).2) = b := by
  have h : s(b.out.1, b.out.2) = b := b.out_eq
  unfold bondEnds
  split
  · exact h
  · exact Sym2.eq_swap.trans h

theorem bondEnds_order (b : Sym2 (Site d)) :
    (toLex (bondEnds b).1 : Lex (Fin d → ℤ)) ≤ toLex (bondEnds b).2 := by
  unfold bondEnds
  split
  · assumption
  · exact le_of_not_ge ‹_›

variable (T : Set (List ℕ)) (S : List ℕ → Site d) (b : Sym2 (Site d))

abbrev LeftTerminal := {t : Terminal T // t.bond S = b ∧ t.site S = (bondEnds b).1}

abbrev RightTerminal := {t : Terminal T // t.bond S = b ∧ t.site S ≠ (bondEnds b).1}

@[instance_reducible] def leftTerminalFintype (hf : (bondTerminals T S b).Finite) : Fintype (LeftTerminal T S b) :=
  (hf.subset (fun _ ht ↦ ht.1) :
    {t : Terminal T | t.bond S = b ∧ t.site S = (bondEnds b).1}.Finite).fintype

@[instance_reducible] def rightTerminalFintype (hf : (bondTerminals T S b).Finite) : Fintype (RightTerminal T S b) :=
  (hf.subset (fun _ ht ↦ ht.1) :
    {t : Terminal T | t.bond S = b ∧ t.site S ≠ (bondEnds b).1}.Finite).fintype

def bondSidesEquiv : LeftTerminal T S b ⊕ RightTerminal T S b ≃ ↥(bondTerminals T S b) where
  toFun := Sum.elim (fun t ↦ ⟨t.val, t.property.1⟩) (fun t ↦ ⟨t.val, t.property.1⟩)
  invFun t := if h : t.val.site S = (bondEnds b).1 then .inl ⟨t.val, t.property, h⟩
    else .inr ⟨t.val, t.property, h⟩
  left_inv t := by
    cases t with
    | inl l => simp [l.property.2]
    | inr r => simp [r.property.2]
  right_inv t := by
    by_cases h : t.val.site S = (bondEnds b).1 <;> simp [h]

theorem card_bondSides [Fintype (LeftTerminal T S b)] [Fintype (RightTerminal T S b)]
    (hf : (bondTerminals T S b).Finite) :
    Fintype.card (LeftTerminal T S b) + Fintype.card (RightTerminal T S b) =
      bondTerminalNumber T S b := by
  let := hf.fintype
  rw [← Fintype.card_sum, Fintype.card_congr (bondSidesEquiv T S b)]
  exact Set.fintypeCard_eq_ncard _

variable {T S b}

private theorem terminal_orientations {t : Terminal T} (h : t.bond S = b) :
    (t.site S = (bondEnds b).1 ∧ t.toward S = (bondEnds b).2) ∨
    (t.site S = (bondEnds b).2 ∧ t.toward S = (bondEnds b).1) :=
  Sym2.eq_iff.mp ((t.bond_eq_site_toward S).symm.trans (h.trans (bondEnds_mk b).symm))

theorem LeftTerminal.toward_eq (l : LeftTerminal T S b) : l.val.toward S = (bondEnds b).2 := by
  rcases terminal_orientations l.property.1 with h | h
  · exact h.2
  · exact h.2.trans (l.property.2.symm.trans h.1)

theorem RightTerminal.site_toward (r : RightTerminal T S b) :
    r.val.site S = (bondEnds b).2 ∧ r.val.toward S = (bondEnds b).1 :=
  (terminal_orientations r.property.1).resolve_left (fun h ↦ r.property.2 h.1)

/-- The possible opposite pairs are exactly the cross pairs for a spatial
bond; every such cross pair is admissible. -/
theorem bondSides_opposite (l : LeftTerminal T S b) (r : RightTerminal T S b) :
    Opposite S l.val r.val := by
  refine ⟨fun h ↦ r.property.2 (h ▸ l.property.2), ?_, ?_⟩
  · exact l.property.2.trans r.site_toward.2.symm
  · exact l.toward_eq.trans r.site_toward.1.symm

theorem orient_opposite {t u : Terminal T} (h : Opposite S t u) (ht : t.bond S = b)
    (hne : t.site S ≠ t.toward S) :
    ∃ (l : LeftTerminal T S b) (r : RightTerminal T S b),
      (l.val = t ∧ r.val = u) ∨ (l.val = u ∧ r.val = t) := by
  have hu := (h.bond_eq S).symm.trans ht
  by_cases hleft : t.site S = (bondEnds b).1
  · refine ⟨⟨t, ht, hleft⟩, ⟨u, hu, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    intro hbad
    exact hne (hleft.trans (hbad.symm.trans h.2.2.symm))
  · let r : RightTerminal T S b := ⟨t, ht, hleft⟩
    exact ⟨⟨u, hu, h.2.2.symm.trans r.site_toward.2⟩, r, Or.inr ⟨rfl, rfl⟩⟩

variable (T S b) [Fintype (LeftTerminal T S b)] [Fintype (RightTerminal T S b)]

/-- Finite true pairs to condition on, oriented by the spatial bond. -/
def bondTruePairs : Finset (LeftTerminal T S b × RightTerminal T S b) := by
  classical
  exact Finset.univ.filter (fun p ↦ TruePair p.1.val p.2.val)

@[simp] theorem mem_bondTruePairs {p : LeftTerminal T S b × RightTerminal T S b} :
    p ∈ bondTruePairs T S b ↔ TruePair p.1.val p.2.val := by
  classical
  simp [bondTruePairs]

theorem bondTruePairs_fst_injOn :
    Set.InjOn Prod.fst (bondTruePairs T S b : Set (LeftTerminal T S b × RightTerminal T S b)) := by
  rintro p hp q hq heq
  refine Prod.ext heq (Subtype.ext ?_)
  have hp' := (mem_bondTruePairs T S b).mp hp
  have hq' := (mem_bondTruePairs T S b).mp hq
  rw [show p.1 = q.1 from heq] at hp'
  exact hp'.unique_partner hq'

theorem bondTruePairs_snd_injOn :
    Set.InjOn Prod.snd (bondTruePairs T S b : Set (LeftTerminal T S b × RightTerminal T S b)) := by
  rintro p hp q hq heq
  refine Prod.ext (Subtype.ext ?_) heq
  have hp' := ((mem_bondTruePairs T S b).mp hp).symm
  have hq' := ((mem_bondTruePairs T S b).mp hq).symm
  rw [show p.2 = q.2 from heq] at hp'
  exact hp'.unique_partner hq'

/-- Every true tree pair on a nondegenerate bond is included in the finite
conditioning set in the unique left-to-right orientation. -/
theorem truePair_mem_bondTruePairs {t u : Terminal T} (h : TruePair t u)
    (ht : t.bond S = b) (hne : t.site S ≠ t.toward S) :
    ∃ p ∈ bondTruePairs T S b, s(p.1.val, p.2.val) = s(t, u) := by
  obtain ⟨l, r, ho⟩ := orient_opposite (h.opposite S) ht hne
  rcases ho with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨(l,r), (mem_bondTruePairs T S b).mpr (hl ▸ hr ▸ h), by rw [hl, hr]⟩
  · exact ⟨(l,r), (mem_bondTruePairs T S b).mpr (hl ▸ hr ▸ h.symm),
      by rw [hl, hr, Sym2.eq_swap]⟩

end BRW
