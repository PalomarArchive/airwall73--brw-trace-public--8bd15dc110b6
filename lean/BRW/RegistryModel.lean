module

public import Mathlib
public import BRW.Tree

@[expose] public section

/-!
# The spatial trace of critical branching random walk

Sections 1.1–1.2 of the 23 December 2026 manuscript by Bai, Chen, Li, Liu and Peres.
Children are numbered from zero. Genealogical addresses are words read from the root.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

open scoped Classical

namespace BRW.Palomar

/-- The lattice ℤᵈ. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The tree instructions and the signed direction of each potential incoming edge. -/
abbrev Draw (d : ℕ) := KestenSample × (List ℕ → Fin d × Bool)

/-- All coordinates are independent. On the spine use marked families, elsewhere p. -/
def sampleLaw (p : CriticalOffspring) (d : ℕ) [NeZero d] : Measure (Draw d) :=
  ((Measure.infinitePi fun _ : ℕ ↦ p.markedLaw.toMeasure).prod
    (Measure.infinitePi fun _ : List ℕ ↦ p.μ.toMeasure)).prod
    (Measure.infinitePi fun _ : List ℕ ↦ (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)

/-- An address occurs if each child index is valid at its parent. -/
def tree (t : KestenSample) : Set (List ℕ) :=
  {v | ∀ i : Fin v.length, v.get i < kestenDegree t (v.take i)}

variable {d : ℕ}

/-- The positive coordinate vector. -/
def axis (i : Fin d) : Site d := Pi.single i 1

/-- Signed unit increment. -/
def step (a : Fin d × Bool) : Site d :=
  fun i ↦ if i = a.1 then (if a.2 then 1 else -1) else 0

/-- Sum the increments on the path from the root to w. -/
def location (ω : Draw d) (w : List ℕ) : Site d :=
  List.reverseRecOn (motive := fun _ => Site d) w 0
    (fun parent j site => site + step (ω.2 (parent ++ [j])))

/-- The vertex set of H identifies all particles visiting the same site. -/
def visited (ω : Draw d) : Set (Site d) := location ω '' tree ω.1

/-- The empty word puts the origin in H. -/
def origin (ω : Draw d) : visited ω :=
  ⟨0, [], fun i ↦ Fin.elim0 i, by simp [location]⟩

/-- A lattice bond occurs once in H if traversed by at least one tree edge. -/
def present (ω : Draw d) (x y : Site d) : Prop :=
  (∃ i, y = x + axis i ∨ x = y + axis i) ∧
  ∃ w, w ≠ [] ∧ w ∈ tree ω.1 ∧ w.dropLast ∈ tree ω.1 ∧
    ((location ω w.dropLast = x ∧ location ω w = y) ∨
     (location ω w.dropLast = y ∧ location ω w = x))

/-- Distinct neighbours along traversed bonds, even if a bond is used many times. -/
def neighbors (ω : Draw d) (x : visited ω) : Finset (visited ω) :=
  ((Finset.univ.biUnion fun i : Fin d => {x.val + axis i, x.val - axis i}).subtype
    (· ∈ visited ω)).filter fun y ↦ present ω x.val y.val

section Walk
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (N : V → Finset V)

/-- Choose a neighbour uniformly. An isolated site holds. -/
def jump (x : V) : PMF V :=
  if h : (N x).Nonempty then PMF.uniformOfFinset (N x) h else PMF.pure x

/-- One-step transition kernel of the simple random walk. -/
def kernel : Kernel V V := Kernel.ofFunOfCountable fun x => (jump N x).toMeasure

instance : IsMarkovKernel (kernel N) :=
  ⟨fun x => PMF.toMeasure.isProbabilityMeasure (jump N x)⟩

/-- From a path through time n, take a step from the last vertex. -/
def transition (n : ℕ) : Kernel (↥(Finset.Iic n) → V) V :=
  (kernel N).comap (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (X := fun _ : ↥(Finset.Iic n) => V) _)

instance (n : ℕ) : IsMarkovKernel (transition N n) := by
  unfold transition
  infer_instance

end Walk

/-- Conditional on the trace, the probability of at least one strictly positive return. -/
def returnProb (ω : Draw d) : ℝ≥0∞ :=
  Kernel.trajMeasure (X := fun _ => ↥(visited ω)) (Measure.dirac (origin ω))
    (transition (neighbors ω)) {w | ∃ i : ℕ, w (i + 1) = origin ω}

/-- Indicators indexed by the base point and positive direction of a lattice bond. -/
abbrev Bonds := Site 5 → Fin 5 → Bool

/-- The observed trace, without any genealogical labels or multiplicities. -/
def bonds (ω : Draw 5) : Bonds :=
  fun x i ↦ if present ω x (x + axis i) then true else false

/-- A real current in positive coordinates. Reversing a bond negates its current. -/
abbrev Current := Site 5 → Fin 5 → ℝ

/-- One orientation per edge of H, pointing along a positive coordinate. -/
abbrev Edge (ω : Draw 5) := {q : ↥(visited ω) × ↥(visited ω) //
  present ω q.1.val q.2.val ∧ ∃ i, q.2.val = q.1.val + axis i}

/-- Read a lattice current on the edges of H. -/
def onEdges (ω : Draw 5) (K : Current) (e : Edge ω) : ℝ :=
  K e.val.1.val e.property.2.choose

/-- Net outward current is one at the root and zero elsewhere.
At each vertex at most ten incident edges contribute to the sum. -/
def UnitFlow (ω : Draw 5) (J : Edge ω → ℝ) : Prop :=
  ∀ x : visited ω, (∑' e : Edge ω, J e *
    ((if e.val.1 = x then 1 else 0) - (if e.val.2 = x then 1 else 0))) =
    if x = origin ω then 1 else 0

/-- Unit conductances, each undirected bond counted once. -/
def energy (ω : Draw 5) (J : Edge ω → ℝ) : ℝ≥0∞ :=
  ∑' e, ENNReal.ofReal (J e ^ 2)

/-- Effective resistance from the origin to infinity, with empty infimum +∞. -/
def resistance (ω : Draw 5) : ℝ≥0∞ :=
  ⨅ J : Edge ω → ℝ, ⨅ _ : UnitFlow ω J, energy ω J

end BRW.Palomar
