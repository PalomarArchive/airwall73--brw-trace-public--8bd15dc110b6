module

public import BRW.CutEternalTree
public import BRW.IndependentCompletions
public import BRW.StarObservations
public import BRW.BondSides

@[expose] public section

/-! The two-tree experiment of Proposition 3.6. The ordinary and eternal
components share the bondwise completion, including potential pairs with
one terminal in each component. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

abbrev Vertex := List ℕ ⊕ Address
abbrev Incidence := Vertex × Vertex
abbrev ForestNames := (Vertex ⊕ Incidence) → Name

structure Forest where
  ordinary : OrdinarySample
  eternal : SpatialTree starDim

namespace Forest

variable (G : Forest)

def site : Vertex → Site starDim
  | .inl w => position 0 G.ordinary.2 w
  | .inr a => G.eternal.site a

/-- The first component uses rooted stars. In the unrooted component a
vertex is a star precisely when it has at least two distinct neighbors. -/
def isStar : Vertex → Prop
  | .inl w => w ∈ ordinaryTree G.ordinary.1 ∧ IsStar (ordinaryTree G.ordinary.1) w
  | .inr a => a ∈ G.eternal.vertices ∧ ∃ b ∈ G.eternal.vertices,
      ∃ c ∈ G.eternal.vertices, b ≠ c ∧ G.eternal.graph.Adj a b ∧ G.eternal.graph.Adj a c

def adjacent : Vertex → Vertex → Prop
  | .inl u, .inl v =>
      (IsTreeEdge (ordinaryTree G.ordinary.1) v ∧ v.dropLast = u) ∨
      (IsTreeEdge (ordinaryTree G.ordinary.1) u ∧ u.dropLast = v)
  | .inr a, .inr b => a ∈ G.eternal.vertices ∧ b ∈ G.eternal.vertices ∧ G.eternal.graph.Adj a b
  | _, _ => False

/-- An incidence is directed from its carrying star to the other vertex. -/
def terminals : Set Incidence := {p | G.isStar p.1 ∧ G.adjacent p.1 p.2}

def terminalFiber (b : Sym2 (Site starDim)) : Set Incidence :=
  {p ∈ G.terminals | s(G.site p.1, G.site p.2) = b}

/-- Both sides are empty on an infinite fiber, extending the finite-bond
construction to all representatives without assigning an infinite cardinal
to a finite matching law. -/
def side (b : Sym2 (Site starDim)) (left : Bool) : Set Incidence :=
  {p | (G.terminalFiber b).Finite ∧ p ∈ G.terminalFiber b ∧
    (if left then G.site p.1 = (bondEnds b).1 else G.site p.1 ≠ (bondEnds b).1)}

theorem finite_side (b : Sym2 (Site starDim)) (left : Bool) : (G.side b left).Finite := by
  by_cases hf : (G.terminalFiber b).Finite
  · exact hf.subset fun _ hp ↦ hp.2.1
  · have he : G.side b left = ∅ := by ext p; simp [side, hf]
    rw [he]
    exact Set.finite_empty

instance sideFintype (b : Sym2 (Site starDim)) (left : Bool) : Fintype (G.side b left) :=
  (G.finite_side b left).fintype

abbrev LocalPair (b : Sym2 (Site starDim)) := G.side b true × G.side b false

def truePairs (b : Sym2 (Site starDim)) : Finset (G.LocalPair b) :=
  Finset.univ.filter (fun p ↦ p.1.val.swap = p.2.val)

theorem truePairs_matching (b : Sym2 (Site starDim)) : Shearer.IsMatching (G.truePairs b) := by
  have rev (p : G.LocalPair b) (hp : p ∈ G.truePairs b) : p.1.val.swap = p.2.val :=
    (Finset.mem_filter.mp hp).2
  constructor
  · intro p hp r hr h
    refine Prod.ext h (Subtype.ext ?_)
    exact (rev p hp).symm.trans ((congrArg (fun x : G.side b true ↦ x.val.swap) h).trans (rev r hr))
  · intro p hp r hr h
    refine Prod.ext (Subtype.ext ?_) h
    calc
      p.1.val = p.2.val.swap := congrArg Prod.swap (rev p hp)
      _ = r.2.val.swap := congrArg (fun x : G.side b false ↦ x.val.swap) h
      _ = r.1.val := (congrArg Prod.swap (rev r hr)).symm

abbrev Draw := (b : Sym2 (Site starDim)) → Finset (G.LocalPair b)

def completionLaw : Measure G.Draw := Shearer.independentCompletions G.truePairs

instance completion_probability : IsProbabilityMeasure G.completionLaw :=
  Shearer.independentCompletions_probability G.truePairs G.truePairs_matching

def randomization : Measure (ForestNames × G.Draw) :=
  (nameLaw (Vertex ⊕ Incidence)).prod G.completionLaw

instance randomization_probability : IsProbabilityMeasure G.randomization := by
  unfold randomization
  infer_instance

theorem randomization_good :
    ∀ᵐ z ∂G.randomization, Function.Injective z.1 ∧
      ∀ b, Shearer.IsMatching (z.2 b) ∧ G.truePairs b ⊆ z.2 b := by
  have support : ∀ᵐ M ∂G.completionLaw, ∀ b, Shearer.IsMatching (M b) ∧
      G.truePairs b ⊆ M b := Shearer.independentCompletions_good G.truePairs G.truePairs_matching
  apply Filter.Eventually.and
  · exact Measure.quasiMeasurePreserving_fst.ae (names_injective_ae _)
  · exact Measure.quasiMeasurePreserving_snd.ae support

def record (f : ForestNames) (p : Incidence) : NamedTerminal starDim :=
  ⟨f (.inr p), f (.inl p.1), G.site p.1, G.site p.2⟩

def observe (f : ForestNames) (M : G.Draw) : Observations starDim where
  stars := (fun v ↦ (f (.inl v), G.site v)) '' {v | G.isStar v}
  terminals := G.record f '' G.terminals
  root := f (.inl (.inl []))
  pairs := {e | ∃ b, ∃ p ∈ M b, e = (G.record f p.1.val, G.record f p.2.val)}

def ordinarySide (f : ForestNames) : Set Name :=
  (fun w : List ℕ ↦ f (.inl (.inl w))) '' {w | G.isStar (.inl w)}

end Forest

/-- Candidate edges with one carrier on each side. -/
def crossing (D : Observations starDim) (A : Set Name) : Set (NamedEdge starDim) :=
  {e ∈ D.pairs | (e.1.carrier ∈ A ∧ e.2.carrier ∉ A) ∨
    (e.2.carrier ∈ A ∧ e.1.carrier ∉ A)}

end BRW.Cut
