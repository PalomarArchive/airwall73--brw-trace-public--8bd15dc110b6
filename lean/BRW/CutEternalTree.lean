module

public import BRW.MergedStarDimension

@[expose] public section

/-! The ordinary and eternal spatial inputs of §§3.2–3.3. An eternal address
`(n,w)` starts at the ancestor at height `n`. Height zero indexes the ordinary
family of the distinguished root. At positive height the child leading toward
that root is already indexed at the previous height. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal

namespace BRW.Cut

variable [ambientStar : StarDimension]

abbrev Address := ℕ × List ℕ

/-- A countable spatial graph representative. Only its actual vertices,
their sites, and the adjacencies between them are used. -/
structure SpatialTree (d : ℕ) where
  vertices : Set Address
  graph : SimpleGraph Address
  site : Address → Site d

def eternalVertices (ω : KestenSample) : Set Address
  | (0, w) => w ∈ ordinaryTree (fun v ↦ ω.2 (0 :: v))
  | (_ + 1, []) => True
  | (n + 1, j :: w) =>
      j < (ω.1 n).1 ∧ j ≠ (ω.1 n).2.val ∧
        w ∈ ordinaryTree (fun v ↦ ω.2 ((n + 1) :: j :: v))

/-- At the top of a bush, the parent is the next ancestor. -/
def parent : Address → Address
  | (n, []) => (n + 1, [])
  | (n, j :: w) => (n, (j :: w).dropLast)

def ancestorSite {d : ℕ} (δ : StepField d) (y : Site d) : ℕ → Site d
  | 0 => y
  | n + 1 => ancestorSite δ y n + dirVec (δ [n + 1])

/-- A direction at the singleton address `[n+1]` points upwards; a direction
at `n :: w` for nonempty `w` points out along a bush edge. -/
def eternalTree {d : ℕ} (y : Site d) (ω : SpatialSample d) : SpatialTree d where
  vertices := eternalVertices ω.1
  graph :=
    { Adj := fun a b ↦ a ≠ b ∧ (parent a = b ∨ parent b = a)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  site := fun a ↦ position (ancestorSite ω.2 y a.1) (fun w ↦ ω.2 (a.1 :: w)) a.2

def originVertex {d : ℕ} (y : Site d) (ω : SpatialSample d) :
    (eternalTree y ω).vertices := ⟨(0, []), by
      change [] ∈ ordinaryTree (fun v ↦ ω.1.2 (0 :: v))
      exact root_mem_ordinaryTree _⟩

@[simp] theorem origin_site {d : ℕ} (y : Site d) (ω : SpatialSample d) :
    (eternalTree y ω).site (originVertex y ω) = y := by
  change position y (fun w ↦ ω.2 (0 :: w)) [] = y
  exact position_nil _ _

structure PointedTree (d : ℕ) where
  tree : SpatialTree d
  root : tree.vertices

local instance : MeasurableSpace Address := ⊤

instance {d : ℕ} : MeasurableSpace (PointedTree d) :=
  MeasurableSpace.comap (fun t ↦ (t.tree.vertices,
    {p : Address × Address | t.tree.graph.Adj p.1 p.2},
    t.tree.site, t.root.val)) inferInstance

/-- Spatial graph isomorphism preserving the marked vertex, with plane order
and all address labels forgotten. -/
def SameRootedTree {d : ℕ} (s t : PointedTree d) : Prop :=
  ∃ e : s.tree.vertices ≃ t.tree.vertices, e s.root = t.root ∧
    (∀ v, t.tree.site (e v) = s.tree.site v) ∧
    ∀ v w : s.tree.vertices, s.tree.graph.Adj v w ↔ t.tree.graph.Adj (e v) (e w)

abbrev RootedTreeClass (d : ℕ) := Quot (@SameRootedTree d)

def rootAt {d : ℕ} (s : SpatialTree d) (v : s.vertices) : RootedTreeClass d :=
  Quot.mk _ ⟨s, v⟩

/-- Equation (palm). The intensity is a parameter on unrooted representatives;
each choice of an actual vertex contributes once. Rooted test functions live
on isomorphism classes with the quotient sigma algebra. -/
def PalmNormalized {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree starDim) : Prop :=
  ∀ F : RootedTreeClass starDim → ℝ≥0∞, Measurable F →
    (∫⁻ t, ∑' v : (view t).vertices, F (rootAt (view t) v) ∂ν) =
      ∑' y : Site starDim, ∫⁻ ω, F (rootAt (eternalTree y ω) (originVertex y ω)) ∂spatialLaw p starDim

abbrev OrdinarySample := OffspringField × StepField starDim

def ordinarySpatialLaw (p : CriticalOffspring) : Measure OrdinarySample :=
  (ordinaryLaw p).prod (edgeStepLaw starDim)

end BRW.Cut
