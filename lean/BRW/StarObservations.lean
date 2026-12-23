module

public import BRW.StarTerminals
public import BRW.UniformNames

@[expose] public section

/-! The public data of §3.1. Star and terminal names are the only particle
identifiers on this side of the observation map. An edge retains its two
terminal records, so multiple candidate edges between two stars stay distinct. -/

noncomputable section
open LatticeProb

namespace BRW

structure NamedTerminal (d : ℕ) where
  name : Name
  carrier : Name
  site : Site d
  toward : Site d

def NamedTerminal.bond {d : ℕ} (t : NamedTerminal d) := s(t.site, t.toward)

/-- The first terminal is at the first site in the fixed orientation of its bond. -/
abbrev NamedEdge (d : ℕ) := NamedTerminal d × NamedTerminal d

structure Observations (d : ℕ) where
  stars : Set (Name × Site d)
  terminals : Set (NamedTerminal d)
  root : Name
  pairs : Set (NamedEdge d)

namespace Observations

variable {d : ℕ} (D : Observations d)

def terminalsOn (b : Sym2 (Site d)) := {t ∈ D.terminals | t.bond = b}
def edgesOn (b : Sym2 (Site d)) := {e ∈ D.pairs | e.1.bond = b}
def conductance (e : NamedEdge d) : ℕ := 4 * (D.terminalsOn e.1.bond).ncard

end Observations

structure StarNetwork (d : ℕ) where
  vertices : Set (Name × Site d)
  edges : Set (NamedEdge d)
  endpoints : NamedEdge d → Sym2 (Name × Site d)
  projection : NamedEdge d → Sym2 (Site d)
  conductance : NamedEdge d → ℕ

def Observations.network {d : ℕ} (D : Observations d) : StarNetwork d where
  vertices := D.stars
  edges := D.pairs
  endpoints := fun e ↦ s((e.1.carrier, e.1.site), (e.2.carrier, e.2.site))
  projection := fun e ↦ e.1.bond
  conductance := D.conductance

variable {d : ℕ} {T : Set (List ℕ)}
abbrev TreeNames (T : Set (List ℕ)) := (Star T ⊕ Terminal T) → Name

def namedTerminal (S : List ℕ → Site d) (f : TreeNames T) (t : Terminal T) :
    NamedTerminal d :=
  ⟨f (.inr t), f (.inl t.carrier), t.site S, t.toward S⟩

theorem namedTerminal_injective (S : List ℕ → Site d) {f : TreeNames T}
    (hf : Function.Injective f) : Function.Injective (namedTerminal S f) := by
  intro t u h
  exact Sum.inr.inj (hf (congrArg NamedTerminal.name h))

theorem namedTerminal_bond (S : List ℕ → Site d) (f : TreeNames T) (t : Terminal T) :
    (namedTerminal S f t).bond = t.bond S :=
  (t.bond_eq_site_toward S).symm

def namedPair (S : List ℕ → Site d) (f : TreeNames T) (p : Terminal T × Terminal T) :
    NamedEdge d := (namedTerminal S f p.1, namedTerminal S f p.2)

/-- The completion supplies the canonically oriented pairs. This map drops
addresses, parent flags, sibling indices and the plane order. -/
def observeTree (S : List ℕ → Site d) (hr : [] ∈ T) (f : TreeNames T)
    (pairs : Set (Terminal T × Terminal T)) : Observations d where
  stars := Set.range (fun s : Star T ↦ (f (.inl s), S s.val))
  terminals := Set.range (namedTerminal S f)
  root := f (.inl (rootStar hr))
  pairs := namedPair S f '' pairs

theorem observeTree_terminalsOn (S : List ℕ → Site d) (hr : [] ∈ T) (f : TreeNames T)
    (pairs : Set (Terminal T × Terminal T)) (b : Sym2 (Site d)) :
    (observeTree S hr f pairs).terminalsOn b = namedTerminal S f '' bondTerminals T S b := by
  ext t
  constructor
  · rintro ⟨⟨u, rfl⟩, h⟩
    exact ⟨u, (namedTerminal_bond S f u).symm.trans h, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, (namedTerminal_bond S f u).trans hu⟩

theorem observed_terminal_count (S : List ℕ → Site d) (hr : [] ∈ T) (f : TreeNames T)
    (hf : Function.Injective f) (pairs : Set (Terminal T × Terminal T)) (b : Sym2 (Site d)) :
    ((observeTree S hr f pairs).terminalsOn b).ncard = bondTerminalNumber T S b := by
  rw [observeTree_terminalsOn, (namedTerminal_injective S hf).injOn.ncard_image]
  rfl

end BRW
