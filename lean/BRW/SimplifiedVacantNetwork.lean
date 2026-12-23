module

public import BRW.SimplifiedEndpointParticles

@[expose] public section

/-! The native named experiment on a finite endpoint tree. Its unmarked
geometry depends only on the original truncation, and includes true pairs
only between reciprocal directed particle incidences. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical ENNReal
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut
open BRW.Cut (WordAdjacent)

/-- Addressed data needed by the terminal sampling rule on the original endpoint tree. -/
structure VacantNetwork where
  vertices : Set (List ℕ)
  positive : List ℕ → Prop
  site : List ℕ → Site starDim

/-- Construct the whole network before picking any cut, omitting the vacant particle but counting its slot in the parent's degree. -/
def vacantNetwork (ω : SpatialSample starDim) (n : ℕ) : VacantNetwork where
  vertices := {w | w∈kestenTree ω.1 ∧ ¬spine ω.1 (n+1) <+: w}
  positive w := 0<kestenDegree ω.1 w
  site := position 0 ω.2

namespace VacantNetwork
variable (G : VacantNetwork)

/-- The original positive-degree particles, each receiving its own independent name. -/
abbrev Stars := {w : List ℕ // w∈G.vertices ∧ G.positive w}

/-- All directed edges from a star to a retained adjacent particle. -/
abbrev Ends := {q : List ℕ × List ℕ // q.1∈G.vertices ∧ q.2∈G.vertices ∧ G.positive q.1 ∧ WordAdjacent q.1 q.2}

/-- True stars and terminals have disjoint sets of name coordinates. -/
abbrev Names := (G.Stars ⊕ G.Ends) → Name

/-- Lexicographically left terminal coordinates at one physical bond. -/
abbrev Left (b : Sym2 (Site starDim)) := {q : G.Ends // s(G.site q.val.1,G.site q.val.2)=b ∧ G.site q.val.1=(bondEnds b).1}

/-- Lexicographically right terminal coordinates at one physical bond. -/
abbrev Right (b : Sym2 (Site starDim)) := {q : G.Ends // s(G.site q.val.1,G.site q.val.2)=b ∧ G.site q.val.1≠(bondEnds b).1}

/-- Every physical bond has a finite matching in the completed observation. -/
abbrev Draw := (b : Sym2 (Site starDim)) → Finset (G.Left b × G.Right b)

/-- A finite original genealogy has a finite set of occupied directed incidences. -/
theorem finite_ends (h : G.vertices.Finite) : Finite G.Ends :=
  (h.prod h |>.subset (fun q (hq : q.1∈G.vertices ∧ q.2∈G.vertices ∧ G.positive q.1 ∧ WordAdjacent q.1 q.2) ↦ ⟨hq.1,hq.2.1⟩)).to_subtype

/-- A matching is conditioned on the two ends being reciprocal in the original uncut tree. -/
def required (hf : G.vertices.Finite) : G.Draw := by
  let _ := G.finite_ends hf
  exact fun b ↦ @Finset.univ (G.Left b × G.Right b) (Fintype.ofFinite _) |>.filter fun q ↦ q.1.val.val=q.2.val.val.swap

/-- The true-pair filter uses particle addresses and distinguishes repeated crossings of one lattice bond. -/
theorem mem_required (hf : G.vertices.Finite) (b) (q : G.Left b × G.Right b) :
    q∈G.required hf b ↔ q.1.val.val=q.2.val.val.swap := by simp [required]

/-- The true-pair prescriptions on each bond form a matching. -/
theorem required_matching (hf : G.vertices.Finite) (b) : Shearer.IsMatching (G.required hf b) := by
  constructor
  · intro q hq r hr he
    have hw := (G.mem_required hf b q).mp hq
    have hv := (G.mem_required hf b r).mp hr
    have e : q.1=r.1 := he
    rw [e] at hw
    exact Prod.ext e (Subtype.ext (Subtype.ext (Prod.swap_injective (hw.symm.trans hv))))
  · intro q hq r hr he
    have hw := (G.mem_required hf b q).mp hq
    have hv := (G.mem_required hf b r).mp hr
    have e : q.2=r.2 := he
    rw [e] at hw
    exact Prod.ext (Subtype.ext (Subtype.ext (hw.trans hv.symm))) e

/-- Original independent names and independent bond completions conditioned on the true reciprocal incidences of the entire endpoint tree. -/
def law (hf : G.vertices.Finite) : Measure (G.Names × G.Draw) := by
  let _ := G.finite_ends hf
  let _ (b) : Fintype (G.Left b) := Fintype.ofFinite _
  let _ (b) : Fintype (G.Right b) := Fintype.ofFinite _
  exact (nameLaw _).prod (Shearer.independentCompletions (G.required hf))

/-- Read one named incidence in the original geometry. -/
def record (names : G.Names) (q : G.Ends) : NamedTerminal starDim :=
  ⟨names (.inr q),names (.inl ⟨q.val.1,q.property.1,q.property.2.2.1⟩),G.site q.val.1,G.site q.val.2⟩

/-- Public observation of the whole endpoint tree, including every pair in the sampled matching. -/
def observe (root : G.Stars) (X : G.Names × G.Draw) : Observations starDim where
  stars := Set.range fun w : G.Stars ↦ (X.1 (.inl w),G.site w.val)
  terminals := Set.range (G.record X.1)
  root := X.1 (.inl root)
  pairs := {e | ∃ b, ∃ q∈X.2 b, (G.record X.1 q.1.val,G.record X.1 q.2.val)=e}

end VacantNetwork

/-- Within a forward cut cylinder the native vertex set is exactly the finite union read from the two original components. -/
theorem vacantNetwork_vertices {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    (vacantNetwork ω (endpointDepth c d)).vertices=endpointParticles c d := by
  ext w
  have hs := jointCut_slot h
  change spine ω.1 (endpointDepth c d+1)=_ at hs
  simp [vacantNetwork,hs,jointCut_particles h]

/-- All the original names and completions are defined on the same finite geometry regardless of the selected cut. -/
theorem vacantNetwork_finite {c d : SpatialCutPrefix} {ω : SpatialSample starDim} (h : ω∈jointCut c d) :
    (vacantNetwork ω (endpointDepth c d)).vertices.Finite := by
  rw [vacantNetwork_vertices h]
  exact c.1.parents.finite_toSet.union (d.1.parents.finite_toSet.image _)

end BRW.Simplified
