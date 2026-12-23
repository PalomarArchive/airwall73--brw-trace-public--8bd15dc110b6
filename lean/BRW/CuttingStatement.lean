module

public import BRW.CutForest
public import BRW.TreeCompletion
public import BRW.StarTerminalFiniteness

@[expose] public section

/-! Proposition 3.6, as a proposition without a proof. The two sides below
are constructed from the original Kesten input and the ordinary/unrooted
two-tree experiment. The intensity and its measurable representatives are
parameters; its normalization is equation (palm) in §3.2. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal Classical

namespace BRW.Cut

variable [ambientStar : StarDimension]

structure TestInput where
  observations : Observations starDim
  rootSide : Set Name
  edge : NamedEdge starDim

/-- A countable list of slots, where a left entry denotes an unused slot. -/
abbrev Slots (α : Type*) := ℕ → Unit ⊕ α

def entries {α : Type*} (s : Slots α) : Set α := {x | ∃ n, s n = .inr x}

abbrev TestCode :=
  Slots (Name × Site starDim) × Slots (NamedTerminal starDim) × Name ×
    Slots (NamedEdge starDim) × Slots Name × NamedEdge starDim

def decodeTest : TestCode → TestInput
  | (s, t, r, m, a, e) => ⟨⟨entries s, entries t, r, entries m⟩, entries a, e⟩

local instance : MeasurableSpace (NamedTerminal starDim) :=
  MeasurableSpace.comap (fun t ↦ (t.name, t.carrier, t.site, t.toward)) inferInstance

/-- The final sigma algebra under enumeration of the countable named data.
Equivalently a test is measurable when its pullback to the listing space is
measurable. Its value on a configuration is independent of the listing. -/
def measurableTest (Φ : TestInput → ℝ≥0∞) : Prop := Measurable (Φ ∘ decodeTest)

def kestenRootSide (ω : KestenSample) (f : TreeNames (kestenTree ω)) (n : ℕ) :
    Set Name := (fun s ↦ f (.inl s)) '' rootSideStars ω n

/-- The true edge from spine level n to n+1, in the same spatial orientation
as an observed candidate pair. -/
def namedSpineEdge (ω : SpatialSample starDim) (f : TreeNames (kestenTree ω.1)) (n : ℕ) :
    NamedEdge starDim :=
  let u := namedTerminal (position 0 ω.2) f (spineParentTerminal ω.1 n)
  let v := namedTerminal (position 0 ω.2) f (spineChildTerminal ω.1 n)
  if u.site = (bondEnds u.bond).1 then (u, v) else (v, u)

def kestenValue (Φ : TestInput → ℝ≥0∞) (ω : SpatialSample starDim) : ℝ≥0∞ :=
  let T : Set (List ℕ) := kestenTree ω.1
  let S := position 0 ω.2
  if h : ∀ b, (bondTerminals T S b).Finite then
    ∫⁻ z : TreeNames T × BondDraw T S, ∑' n : ℕ, Φ ⟨observeDraw S
      (show [] ∈ T from root_mem_ordinaryTree (kestenDegree ω.1)) z.1 z.2,
      kestenRootSide ω.1 z.1 n, namedSpineEdge ω z.1 n⟩ ∂treeRandomization T S h
  else 0

def forestValue (Φ : TestInput → ℝ≥0∞) (t : OrdinarySample) (u : SpatialTree starDim) : ℝ≥0∞ :=
  let G : Forest := ⟨t, u⟩
  ∫⁻ z : ForestNames × G.Draw, let D := G.observe z.1 z.2
        let A := G.ordinarySide z.1
        ∑' e : crossing D A, (D.conductance e.val : ℝ≥0∞) * Φ ⟨D, A, e.val⟩ ∂G.randomization

instance {d : ℕ} : MeasurableSpace (SpatialTree d) :=
  MeasurableSpace.comap (fun t ↦ (t.vertices,
    {p : Address × Address | t.graph.Adj p.1 p.2}, t.site)) inferInstance

/-- Palm version of the cutting identity for a given intensity. Palm normalization is a hypothesis on ν.
The spine is indexed once by each depth; the sum on the right ranges exactly
over the observed candidates whose two carriers are on different sides. -/
def CuttingIdentityStatement {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → SpatialTree starDim) : Prop :=
  Measurable view → PalmNormalized p ν view →
    ∀ Φ : TestInput → ℝ≥0∞, measurableTest Φ →
      (∫⁻ ω, kestenValue Φ ω ∂spatialLaw p starDim) =
        (2 * (starDim : ℝ≥0∞)) / (p.μ 0) ^ 2 *
          ∫⁻ t, ∫⁻ u, forestValue Φ t (view u) ∂ν ∂ordinarySpatialLaw p

/-- The probability of a leaf, appearing twice in the denominator, is positive. -/
theorem leaf_probability_pos (p : CriticalOffspring) : 0 < p.μ 0 := by
  apply pos_iff_ne_zero.mpr
  intro h₀
  have hsum : 1 + (∑' k : ℕ, ((k - 1 : ℕ) : ℝ≥0∞) * p.μ k) = 1 := by
    calc
      _ = (∑' k : ℕ, p.μ k) + (∑' k : ℕ, ((k - 1 : ℕ) : ℝ≥0∞) * p.μ k) := by
        rw [p.μ.tsum_coe]
      _ = ∑' k : ℕ, (p.μ k + ((k - 1 : ℕ) : ℝ≥0∞) * p.μ k) := ENNReal.tsum_add.symm
      _ = ∑' k : ℕ, (k : ℝ≥0∞) * p.μ k := by
        apply tsum_congr
        intro k
        cases k with
        | zero => simp [h₀]
        | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, add_mul, one_mul]; ac_rfl
      _ = 1 := p.critical
  have hz := ENNReal.tsum_eq_zero.mp ((ENNReal.add_right_inj ENNReal.one_ne_top).mp
    (hsum.trans (add_zero (1 : ℝ≥0∞)).symm))
  apply (ne_of_gt p.variance_pos)
  change p.variance = 0
  rw [← p.tsum_extraChildren, ENNReal.tsum_eq_zero]
  intro k
  rw [mul_assoc, hz k, mul_zero]

end BRW.Cut
