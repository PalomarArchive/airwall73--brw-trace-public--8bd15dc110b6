module

public import BRW.MainStatement
public import BRW.MergedContraction
public import BRW.MergedThomson

@[expose] public section

/-! A realization of the simple trace in the labelled network formalism.
Positive lattice directions orient each bond exactly once. -/

noncomputable section
open LatticeProb Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace BRW.Merged
variable {d : ℕ}

def Forward (x y : Site d) : Prop := ∃ i, y = x + unit i

theorem Forward.asymm {x y : Site d} (h : Forward x y) : ¬Forward y x := by
  obtain ⟨i,rfl⟩ := h
  rintro ⟨j,hj⟩
  have he := congrFun hj i
  by_cases hij : i=j
  · simp [unit,hij] at he
    omega
  · simp [unit,Pi.single_eq_of_ne hij] at he

theorem forward_or_reverse {x y : Site d} (h : (lattice d).Adj x y) :
    Forward x y ∨ Forward y x := by
  obtain ⟨i,hi|hi⟩ := h
  · exact Or.inl ⟨i,hi⟩
  · exact Or.inr ⟨i,hi⟩

variable (ω : SpatialSample d)

abbrev Vertex := ↥(visitedSites 0 ω)

abbrev TraceEdge := {q : Vertex ω × Vertex ω //
  (spatialTrace 0 ω).Adj q.1 q.2 ∧ Forward q.1.val q.2.val}

theorem finite_trace_inc (x : Vertex ω) :
    {e : TraceEdge ω | e.val.1 = x ∨ e.val.2 = x}.Finite := by
  let S := (traceNeighbors 0 ω x : Set (Vertex ω))
  have hf : S.Finite := (traceNeighbors 0 ω x).finite_toSet
  apply (((hf.image (fun y ↦ (x,y))).union (hf.image (fun y ↦ (y,x)))).preimage
    (f := @Subtype.val _ (fun q : Vertex ω × Vertex ω ↦
      (spatialTrace 0 ω).Adj q.1 q.2 ∧ Forward q.1.val q.2.val)) Subtype.val_injective.injOn).subset
  rintro ⟨⟨a,b⟩,ha,hb⟩ (h | h)
  · change a = x at h
    subst a
    exact Or.inl ⟨b,(mem_traceNeighbors_iff ..).mpr ha,rfl⟩
  · change b = x at h
    subst b
    exact Or.inr ⟨a,(mem_traceNeighbors_iff ..).mpr ha.symm,rfl⟩

def traceNet : Network (Vertex ω) (TraceEdge ω) :=
  Network.unitNetwork Subtype.val (finite_trace_inc ω)

theorem inc_cases (x : Vertex ω) (e : TraceEdge ω) (he : e ∈ (traceNet ω).inc x) :
    e.val = (x,(traceNet ω).other x e) ∨ e.val = ((traceNet ω).other x e,x) := by
  have hx := ((traceNet ω).mem_inc x e).mp he
  by_cases h : ((traceNet ω).ends e).1 = x
  · left
    rw [Network.other,ite_eq_left h]
    exact Prod.ext h rfl
  · right
    rw [Network.other,ite_eq_right h]
    exact Prod.ext rfl (hx.resolve_left h)

theorem inc_other_mem (x : Vertex ω) (e : TraceEdge ω) (he : e ∈ (traceNet ω).inc x) :
    (traceNet ω).other x e ∈ traceNeighbors 0 ω x := by
  apply (mem_traceNeighbors_iff ..).mpr
  have ha := e.property.1
  rcases inc_cases ω x e he with h|h
  · rw [h] at ha
    exact ha
  · rw [h] at ha
    exact ha.symm

theorem inc_other_inj (x : Vertex ω) :
    Set.InjOn ((traceNet ω).other x) ↑((traceNet ω).inc x) := by
  intro e he f hf h
  have hn (a b : TraceEdge ω) (ha : a.val = b.val.swap) : False := by
    have ha' := a.property.2
    rw [ha] at ha'
    exact b.property.2.asymm ha'
  rcases inc_cases ω x e he with he'|he' <;> rw [h] at he' <;>
    rcases inc_cases ω x f hf with hf'|hf'
  · exact Subtype.ext (he'.trans hf'.symm)
  · exact (hn e f (by rw [he',hf']; rfl)).elim
  · exact (hn e f (by rw [he',hf']; rfl)).elim
  · exact Subtype.ext (he'.trans hf'.symm)

theorem inc_other_surj (x y : Vertex ω) (hy : y ∈ traceNeighbors 0 ω x) :
    ∃ e ∈ (traceNet ω).inc x, (traceNet ω).other x e = y := by
  have ha := (mem_traceNeighbors_iff ..).mp hy
  rcases forward_or_reverse (show (lattice d).Adj x.val y.val from ha.1) with h|h
  · exact ⟨⟨(x,y),ha,h⟩,((traceNet ω).mem_inc ..).mpr (Or.inl rfl), ite_eq_left rfl⟩
  · exact ⟨⟨(y,x),ha.symm,h⟩,((traceNet ω).mem_inc ..).mpr (Or.inr rfl),
      ite_eq_right (show y ≠ x from ha.symm.ne)⟩

theorem traceNet_active : (traceNet ω).Active := by
  intro x
  obtain ⟨y,hy⟩ := traceNeighbors_nonempty 0 ω x
  obtain ⟨e,he,_⟩ := inc_other_surj ω x y hy
  exact ⟨e,he⟩

theorem inc_sum {R : Type*} [AddCommMonoid R] (x : Vertex ω)
    (u : TraceEdge ω → R) (v : Vertex ω → R)
    (hu : ∀ e ∈ (traceNet ω).inc x, u e = v ((traceNet ω).other x e)) :
    ∑ e ∈ (traceNet ω).inc x, u e = ∑ y ∈ traceNeighbors 0 ω x, v y := by
  exact sum_bij (fun e _ ↦ (traceNet ω).other x e) (inc_other_mem ω x)
    (fun _ he _ hf h ↦ inc_other_inj ω x he hf h)
    (fun y hy ↦ by obtain ⟨e,he,h⟩ := inc_other_surj ω x y hy; exact ⟨e,he,h⟩) hu

theorem traceNet_volume (x : Vertex ω) :
    (traceNet ω).volume x = ((traceNeighbors 0 ω x).card : ℝ) := by
  unfold Network.volume
  rw [inc_sum ω x (traceNet ω).c (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)]
  simp

theorem traceNet_average (x : Vertex ω) (f : Vertex ω → ℝ) :
    (traceNet ω).average f x =
      (∑ y ∈ traceNeighbors 0 ω x, f y) / (traceNeighbors 0 ω x).card := by
  unfold Network.average
  rw [traceNet_volume, inc_sum ω x (fun e ↦ (traceNet ω).c e * f ((traceNet ω).other x e))
    f (fun _ _ ↦ one_mul _)]

end BRW.Merged
