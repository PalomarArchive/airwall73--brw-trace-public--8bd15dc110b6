module

public import BRW.MergedTraceWalk
public import BRW.SimplifiedResistance
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! Converting a lattice current supported on the trace to a labelled
current. The energy is unchanged. The reference direction is positive
in one coordinate, so each bond is counted exactly once. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Simplified.Segment Five
open private visited_of_ambient_adj from BRW.ProofTelescopeEstimate

abbrev LatticeCurrent := Site 5 → Fin 5 → ℝ

variable (ω : SpatialSample 5) (K : LatticeCurrent)

def supported := ∀ x i, ¬ presentBond 0 ω x (x+unit i) → K x i = 0

def restrictFlow (e : TraceEdge ω) := traceFlow ω K e.val.1 e.val.2

theorem restrict_div (hK : supported ω K) (x : Vertex ω) :
    (traceNet ω).div (restrictFlow ω K) x = latticeDivergence K x.val := by
  have he : traceNeighbors 0 ω x = (spatialTrace 0 ω).neighborFinset x := by
    ext y
    rw [mem_traceNeighbors_iff,SimpleGraph.mem_neighborFinset]
  rw [← traceFlow_divergence ω K hK x,Network.div,vertexDivergence]
  refine (inc_sum ω x _ (traceFlow ω K x) ?_).trans ?_
  · intro e hm
    have hn := ((mem_traceNeighbors_iff ..).mp (inc_other_mem ω x e hm)).ne
    rw [restrictFlow,cutSign,show (traceNet ω).ends e = e.val from rfl]
    rcases inc_cases ω x e hm with h|h
    · rw [h]
      simp [hn.symm]
    · rw [h]
      simp [hn.symm,traceFlow]
  · rw [he]
    rfl

theorem restrict_unit (hK : supported ω K)
    (hu : ∀ x, latticeDivergence K x = if x = 0 then 1 else 0) :
    (traceNet ω).UnitFlow (traceRoot 0 ω) (restrictFlow ω K) := by
  intro x
  have h : x.val = 0 ↔ x = traceRoot 0 ω := by
    change x.val = (traceRoot 0 ω).val ↔ x = traceRoot 0 ω
    exact Subtype.ext_iff.symm
  rw [restrict_div ω K hK,hu]
  split_ifs <;> first | rfl | tauto

def fieldIndex (e : TraceEdge ω) : Fin 5 × Site 5 := (e.property.2.choose,e.val.1.val)

theorem fieldIndex_spec (e : TraceEdge ω) :
    e.val.2.val = (fieldIndex ω e).2 + unit (fieldIndex ω e).1 := e.property.2.choose_spec

theorem fieldIndex_inj : Function.Injective (fieldIndex ω) := by
  intro e f he
  refine Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.snd he)) (Subtype.ext ?_))
  rw [fieldIndex_spec ω e,fieldIndex_spec ω f,he]

theorem restrict_value (e : TraceEdge ω) :
    restrictFlow ω K e = K (fieldIndex ω e).2 (fieldIndex ω e).1 := by
  have hv := forwardValue_step K (fieldIndex ω e).2 (fieldIndex ω e).1
  rw [restrictFlow,traceFlow,fieldIndex_spec]
  exact (congrArg₂ (· - ·) hv.1 hv.2).trans (sub_zero _)

theorem restrict_energy (hK : supported ω K) :
    (traceNet ω).energy (restrictFlow ω K) = latticeFlowEnergy K := by
  let f (q : Fin 5 × Site 5) := ENNReal.ofReal (K q.2 q.1 ^ 2)
  have hs : Function.support f ⊆ Set.range (fieldIndex ω) := by
    rintro ⟨i,x⟩ h
    have hp : presentBond 0 ω x (x+unit i) := by
      by_contra hn
      exact h (by simp [f,hK x i hn])
    let u : Vertex ω := ⟨x,visited_of_ambient_adj hp.symm⟩
    let v : Vertex ω := ⟨x+unit i,visited_of_ambient_adj hp⟩
    let e : TraceEdge ω := ⟨(u,v),hp,i,rfl⟩
    refine ⟨e,Prod.ext ?_ rfl⟩
    have hx : x + unit i = x + unit (fieldIndex ω e).1 := fieldIndex_spec ω e
    by_contra hn
    have hi := congrFun hx i
    simp [unit,Pi.single_eq_of_ne (Ne.symm hn)] at hi
  calc
    _ = ∑' e, f (fieldIndex ω e) := by
      apply tsum_congr
      intro e
      rw [restrict_value,show (traceNet ω).c e = 1 from rfl, div_one]
    _ = ∑' q, f q := (fieldIndex_inj ω).tsum_eq hs
    _ = _ := by rw [ENNReal.tsum_prod',tsum_fintype]; rfl

end BRW.Merged
