module

public import BRW.Model
public import BRW.Walk

@[expose] public section

/-! The two assertions of Theorem 1.6. After fixing a spatial tree, the walk
has state space exactly the sites of its simple trace. -/

noncomputable section

open LatticeProb MeasureTheory

namespace BRW

variable {d : ℕ}

def traceNeighbors (y : Site d) (ω : SpatialSample d) (x : visitedSites y ω) :
    Finset (visitedSites y ω) := by
  classical
  exact ((nbrFinset x.val).subtype (· ∈ visitedSites y ω)).filter ((spatialTrace y ω).Adj x)

theorem mem_traceNeighbors_iff (y : Site d) (ω : SpatialSample d) (x z : visitedSites y ω) :
    z ∈ traceNeighbors y ω x ↔ (spatialTrace y ω).Adj x z := by
  classical
  simp only [traceNeighbors, Finset.mem_filter, Finset.mem_subtype]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  simp only [nbrFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  obtain ⟨i, hi | hi⟩ := h.1
  · exact ⟨i, Or.inl hi⟩
  · change x.val = z.val + unit i at hi
    exact ⟨i, Or.inr (by rw [hi]; abel)⟩

private def particleSite (y : Site d) (ω : SpatialSample d) (w : List ℕ)
    (hw : w ∈ kestenTree ω.1) : visitedSites y ω :=
  ⟨position y ω.2 w, w, hw, rfl⟩

private theorem trace_child_adj (y : Site d) (ω : SpatialSample d) (w : List ℕ) (j : ℕ)
    (hw : w ∈ kestenTree ω.1) (hc : w ++ [j] ∈ kestenTree ω.1) :
    (spatialTrace y ω).Adj (particleSite y ω w hw) (particleSite y ω (w ++ [j]) hc) := by
  change (ambientTrace (kestenTree ω.1 : Set (List ℕ)) (position y ω.2)).Adj
    (position y ω.2 w) (position y ω.2 (w ++ [j]))
  apply (ambientTrace_adj_iff _ _ _).2
  exact ⟨w ++ [j], by simp, hc, by rw [List.dropLast_concat]; exact hw,
    Or.inl ⟨by simp only [List.dropLast_concat], rfl⟩⟩

/-- Every site in H is reached from the root along its particle's ancestral path. -/
theorem traceRoot_reachable (y : Site d) (ω : SpatialSample d) (x : visitedSites y ω) :
    (spatialTrace y ω).Reachable (traceRoot y ω) x := by
  obtain ⟨x, w, hw, rfl⟩ := x
  change (spatialTrace y ω).Reachable (traceRoot y ω) (particleSite y ω w hw)
  induction w using List.reverseRecOn with
  | nil =>
    have h : particleSite y ω [] hw = traceRoot y ω := Subtype.ext (position_nil _ _)
    rw [h]
  | append_singleton w j ih =>
    have hp := Descriptive.Tree.mem_of_append hw
    exact (ih hp).trans (trace_child_adj y ω w j hp hw).reachable

/-- The isolated-vertex convention of the generic walk never applies on H. -/
theorem traceNeighbors_nonempty (y : Site d) (ω : SpatialSample d) (x : visitedSites y ω) :
    (traceNeighbors y ω x).Nonempty := by
  obtain ⟨x, w, hw, rfl⟩ := x
  change (traceNeighbors y ω (particleSite y ω w hw)).Nonempty
  induction w using List.reverseRecOn with
  | nil =>
    have hc := spine_mem_kestenTree ω.1 1
    exact ⟨_, (mem_traceNeighbors_iff _ _ _ _).2 (trace_child_adj y ω [] _ hw hc)⟩
  | append_singleton w j _ =>
    have hp := Descriptive.Tree.mem_of_append hw
    exact ⟨_, (mem_traceNeighbors_iff _ _ _ _).2 (trace_child_adj y ω w j hp hw).symm⟩

/-- Return probability on the fixed sample, started at its root. -/
def traceReturnProb (y : Site d) (ω : SpatialSample d) : ENNReal :=
  walkLaw (traceNeighbors y ω) (traceRoot y ω) (returnsInfinitelyOften (traceRoot y ω))

/-- Theorem 1.6 as a proposition. The outer probability samples the tree and
its edge steps. The inner probability runs SRW on that specific trace. -/
def MainTheoremStatement : Prop :=
  (∀ p : CriticalOffspring, ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0) ∧
  (∀ (p : CriticalOffspring) (d : ℕ) [NeZero d], 6 ≤ d →
    ∀ᵐ ω ∂spatialLaw p d, traceReturnProb 0 ω = 1)

end BRW
