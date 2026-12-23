module

public import BRW.TreeCompletion

@[expose] public section

/-! The inclusion law for a finite family of disjoint *unordered* opposite
pairs. Spatial orientation gives each pair a unique left-to-right representative. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW

variable {d : ℕ} (T : Set (List ℕ)) (S : List ℕ → Site d) (b : Sym2 (Site d))

abbrev OppositeBondPair := {e : Sym2 (Terminal T) //
  ∃ t u, e = s(t,u) ∧ Opposite S t u ∧ t.bond S = b}

def unorderedBondPair : (LeftTerminal T S b × RightTerminal T S b) ↪ OppositeBondPair T S b where
  toFun p := ⟨s(p.1.val,p.2.val), p.1.val, p.2.val, rfl, bondSides_opposite p.1 p.2, p.1.property.1⟩
  inj' := by
    intro p q h
    have hv : s(p.1.val,p.2.val) = s(q.1.val,q.2.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hv with hq | hq
    · exact Prod.ext (Subtype.ext hq.1) (Subtype.ext hq.2)
    · exact ((bondSides_opposite p.1 q.2).1 hq.1).elim

def unorderedBondEquiv (hn : ∀ t : Terminal T, t.bond S = b → t.site S ≠ t.toward S) :
    (LeftTerminal T S b × RightTerminal T S b) ≃ OppositeBondPair T S b :=
  Equiv.ofBijective (unorderedBondPair T S b) ⟨(unorderedBondPair T S b).injective, by
    rintro ⟨e, t, u, rfl, ho, hb⟩
    obtain ⟨l, r, h⟩ := orient_opposite ho hb (hn t hb)
    refine ⟨(l,r), Subtype.ext ?_⟩
    change s(l.val,r.val) = s(t,u)
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
    · rw [hl, hr, Sym2.eq_swap]⟩

/-- Distinct pairs share no terminal. This condition uses the two-element
sets of their actual terminals and does not use an orientation. -/
def DisjointBondFamily (m : Finset (OppositeBondPair T S b)) : Prop :=
  (m : Set (OppositeBondPair T S b)).PairwiseDisjoint (fun e ↦ (e.val : Set (Terminal T)))

private theorem orient_isMatching
    (hn : ∀ t : Terminal T, t.bond S = b → t.site S ≠ t.toward S)
    (m : Finset (OppositeBondPair T S b)) (hm : DisjointBondFamily T S b m) :
    Shearer.IsMatching (m.map (unorderedBondEquiv T S b hn).symm.toEmbedding) := by
  let E := unorderedBondEquiv T S b hn
  have mem {p : LeftTerminal T S b × RightTerminal T S b} (hp : p ∈ m.map E.symm.toEmbedding) :
      E p ∈ m := Finset.mem_map_equiv.mp hp
  have uniq {p q : LeftTerminal T S b × RightTerminal T S b}
      (hp : p ∈ m.map E.symm.toEmbedding) (hq : q ∈ m.map E.symm.toEmbedding)
      {t : Terminal T} (ht : t ∈ s(p.1.val,p.2.val)) (hu : t ∈ s(q.1.val,q.2.val)) :
      p = q := by
    by_contra hne
    have hd := hm (mem hp) (mem hq) (fun he ↦ hne (E.injective he))
    exact Set.disjoint_left.mp hd ht hu
  constructor
  · intro p hp q hq h
    apply uniq hp hq (Sym2.mem_mk_left _ _)
    rw [show p.1.val = q.1.val from congrArg Subtype.val h]
    exact Sym2.mem_mk_left _ _
  · intro p hp q hq h
    apply uniq hp hq (Sym2.mem_mk_right _ _)
    rw [show p.2.val = q.2.val from congrArg Subtype.val h]
    exact Sym2.mem_mk_right _ _

/-- Equation (complete) on the spatial terminal fiber, before conditioning on
the true matching. The reference draw is read as an unordered family. -/
theorem bondLaw_contains_unordered (y : Site d) (δ : StepField d)
    (hf : (bondTerminals T (position y δ) b).Finite)
    (m : Finset (OppositeBondPair T (position y δ) b))
    (hm : DisjointBondFamily T (position y δ) b m) (hN : 2 ≤ bondTerminalNumber T (position y δ) b) :
    treeBondLaw T (position y δ) b hf {s | m ⊆ s.map (unorderedBondPair T (position y δ) b)} =
      (4 * (bondTerminalNumber T (position y δ) b : ℝ≥0∞))⁻¹ ^ m.card := by
  let hn := fun (t : Terminal T) (_ : t.bond (position y δ) = b) ↦ (t.site_adj_toward y δ).ne
  let E := unorderedBondEquiv T (position y δ) b hn
  have hevent : {s : Finset (LeftTerminal T (position y δ) b × RightTerminal T (position y δ) b) |
      m ⊆ s.map (unorderedBondPair T (position y δ) b)} =
      {s | m.map E.symm.toEmbedding ⊆ s} := by
    ext s
    exact (Finset.map_symm_subset (f := E)).symm
  rw [hevent, treeBondLaw_contains T (position y δ) b hf _ (orient_isMatching T _ b hn m hm) hN,
    Finset.card_map]

end BRW
