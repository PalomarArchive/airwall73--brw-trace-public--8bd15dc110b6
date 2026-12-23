module

public import BRW.BondSides
public import BRW.StarObservations

@[expose] public section

/-! Deterministic projection from the bond matchings to the named network.
The count in the mass estimate is the count of distinct terminal pairs, so
parallel candidate edges between the same two stars are counted separately. -/

noncomputable section
open LatticeProb
open scoped BigOperators

namespace BRW

variable {d : ℕ} {T : Set (List ℕ)} {S : List ℕ → Site d}

abbrev BondDraw (T : Set (List ℕ)) (S : List ℕ → Site d) :=
  (b : Sym2 (Site d)) → Finset (LeftTerminal T S b × RightTerminal T S b)

def forgetBondPair {b : Sym2 (Site d)} (p : LeftTerminal T S b × RightTerminal T S b) :
    Terminal T × Terminal T := (p.1.val, p.2.val)

/-- The oriented union over all bonds. -/
def drawPairs (M : BondDraw T S) : Set (Terminal T × Terminal T) :=
  {p | ∃ b, ∃ e ∈ M b, forgetBondPair e = p}

theorem drawPairs_opposite (M : BondDraw T S) {p} (h : p ∈ drawPairs M) :
    Opposite S p.1 p.2 := by
  obtain ⟨b, e, he, rfl⟩ := h
  exact bondSides_opposite e.1 e.2

variable (S)

def observeDraw (hr : [] ∈ T) (f : TreeNames T) (M : BondDraw T S) : Observations d :=
  observeTree S hr f (drawPairs M)

def observedEdgesOn (f : TreeNames T) (M : BondDraw T S) (b : Sym2 (Site d)) :
    Finset (NamedEdge d) := by
  classical
  exact (M b).image (fun p ↦ namedPair S f (forgetBondPair p))

/-- The observable fiber consists precisely of the names of the pairs sampled
at that bond, without a union over any other bond. -/
theorem observeDraw_edgesOn (hr : [] ∈ T) (f : TreeNames T) (M : BondDraw T S) (b : Sym2 (Site d)) :
    (observeDraw S hr f M).edgesOn b = (observedEdgesOn S f M b : Set (NamedEdge d)) := by
  classical
  ext e
  constructor
  · rintro ⟨⟨p, ⟨c, q, hq, rfl⟩, rfl⟩, hbond⟩
    have heqb : c = b := q.1.property.1.symm.trans ((namedTerminal_bond S f q.1.val).symm.trans hbond)
    subst c
    exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨forgetBondPair p, ⟨b, p, hp, rfl⟩, rfl⟩,
      (namedTerminal_bond S f p.1.val).trans p.1.property.1⟩

theorem observeDraw_conductance (hr : [] ∈ T) (f : TreeNames T) (hf : Function.Injective f)
    (M : BondDraw T S) (b : Sym2 (Site d)) {e : NamedEdge d}
    (he : e ∈ (observeDraw S hr f M).edgesOn b) :
    (observeDraw S hr f M).conductance e = 4 * bondTerminalNumber T S b := by
  have hb : e.1.bond = b := he.2
  rw [Observations.conductance, hb]
  exact congrArg (4 * ·) (observed_terminal_count S hr f hf (drawPairs M) b)

/-- On a fixed bond a matching uses a different left and right terminal for
each of its edges. -/
theorem two_mul_draw_card_le (M : BondDraw T S) (b : Sym2 (Site d))
    (hfin : (bondTerminals T S b).Finite)
    (hfst : Set.InjOn Prod.fst (M b : Set (LeftTerminal T S b × RightTerminal T S b)))
    (hsnd : Set.InjOn Prod.snd (M b : Set (LeftTerminal T S b × RightTerminal T S b))) :
    2 * (M b).card ≤ bondTerminalNumber T S b := by
  classical
  let := leftTerminalFintype T S b hfin
  let := rightTerminalFintype T S b hfin
  have hL : (M b).card ≤ Fintype.card (LeftTerminal T S b) := by
    rw [← Finset.card_image_of_injOn hfst]
    exact Finset.card_le_univ _
  have hR : (M b).card ≤ Fintype.card (RightTerminal T S b) := by
    rw [← Finset.card_image_of_injOn hsnd]
    exact Finset.card_le_univ _
  rw [← card_bondSides T S b hfin]
  omega

/-- Equation (pairmass) for the conductance of the actual observed candidates
with projection b. The summation fiber is identified by `observeDraw_edgesOn`. -/
theorem observeDraw_mass_le (hr : [] ∈ T) (f : TreeNames T) (hf : Function.Injective f)
    (M : BondDraw T S) (b : Sym2 (Site d)) (hfin : (bondTerminals T S b).Finite)
    (hfst : Set.InjOn Prod.fst (M b : Set (LeftTerminal T S b × RightTerminal T S b)))
    (hsnd : Set.InjOn Prod.snd (M b : Set (LeftTerminal T S b × RightTerminal T S b))) :
    ∑ e ∈ observedEdgesOn S f M b, (observeDraw S hr f M).conductance e ≤
      2 * (bondTerminalNumber T S b)^2 := by
  classical
  let N := bondTerminalNumber T S b
  have hc : (observedEdgesOn S f M b).card ≤ (M b).card := Finset.card_image_le
  have hk := two_mul_draw_card_le S M b hfin hfst hsnd
  have h2 : 2 * (observedEdgesOn S f M b).card ≤ N := by dsimp [N]; omega
  calc
    _ = ∑ _e ∈ observedEdgesOn S f M b, 4 * N := by
      apply Finset.sum_congr rfl
      intro e he
      apply observeDraw_conductance S hr f hf M b
      rwa [observeDraw_edgesOn]
    _ = (2 * (observedEdgesOn S f M b).card) * (2 * N) := by simp; ring
    _ ≤ N * (2 * N) := Nat.mul_le_mul_right _ h2
    _ = 2 * N^2 := by ring

end BRW
