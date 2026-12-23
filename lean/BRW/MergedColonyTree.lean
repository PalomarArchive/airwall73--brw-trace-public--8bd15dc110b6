module

public import BRW.MergedTransfer
public import BRW.MergedOrderedTree

@[expose] public section

/-! Dec23 §7.1. Contract exactly the internal edges. A surviving
parent-child edge still separates the descendant class from its
complement, and retains its own physical bond in Γ. -/

noncomputable section
open SimpleGraph LatticeProb
open scoped Classical

namespace BRW.Merged.Contracted
open Colonies (Particle ParticleAdj)
open Simplified.Dimer

variable {d : ℕ} [NeZero d] (ω : SpatialSample d)

structure Link where
  u : Particle ω.1
  v : Particle ω.1
  down : Words.Child (T := (kestenTree ω.1 : Set (List ℕ))) u v
  ext : colonyOf 0 ω u ≠ colonyOf 0 ω v

variable {ω}

def Link.src (e : Link ω) := colonyOf 0 ω e.u
def Link.dst (e : Link ω) := colonyOf 0 ω e.v

variable (ω)

def graph : SimpleGraph (Colon ω) where
  Adj a b := ∃ e : Link ω, (e.src = a ∧ e.dst = b) ∨ (e.src = b ∧ e.dst = a)
  symm := ⟨fun _ _ ⟨e,h⟩ ↦ ⟨e,Or.symm h⟩⟩
  loopless := ⟨fun _ ⟨e,h⟩ ↦ by
    rcases h with h|h <;> exact e.ext (h.1.trans h.2.symm)⟩

theorem from_root (C : Colon ω) : (graph ω).Reachable (gammaRoot ω) C := by
  induction C using Quot.inductionOn with
  | _ t =>
    obtain ⟨w,hw⟩ := t
    induction w using List.reverseRecOn with
    | nil => exact Reachable.rfl
    | append_singleton w k ih =>
      have hu := Descriptive.Tree.mem_of_append hw
      let u : Particle ω.1 := ⟨w,hu⟩
      let v : Particle ω.1 := ⟨w ++ [k],hw⟩
      apply (ih hu).trans
      by_cases he : colonyOf 0 ω u = colonyOf 0 ω v
      · change (graph ω).Reachable (colonyOf 0 ω u) (colonyOf 0 ω v)
        rw [he]
      · exact Adj.reachable (show (graph ω).Adj (colonyOf 0 ω u) (colonyOf 0 ω v) from
          ⟨⟨u,v,⟨k,rfl⟩,he⟩,Or.inl ⟨rfl,rfl⟩⟩)

variable {ω}
namespace Link
variable (e : Link ω)

theorem same {a b : Particle ω.1} (ha : ParticleAdj a b)
    (hne : s(a,b) ≠ s(e.u,e.v)) :
    (e.v.val <+: a.val) ↔ (e.v.val <+: b.val) :=
  Words.separates e.down (Adj.reachable (deleteEdges_adj.mpr ⟨ha,hne⟩))

/-- The root side is well-defined on the actual quotient, including
colonies containing internal paths of arbitrary length. -/
def side : Colon ω → Prop := Quot.lift (fun a ↦ ¬ e.v.val <+: a.val) (by
  intro a b hab
  apply propext
  apply not_congr
  apply e.same hab.1
  intro he
  have eq : colonyOf 0 ω a = colonyOf 0 ω b := Quot.sound hab
  apply e.ext
  rcases Sym2.eq_iff.mp he with h|h
  · rw [← h.1,← h.2,eq]
  · rw [← h.1,← h.2,eq])

theorem src_in : e.side e.src := by
  intro hp
  have hl := hp.length_le
  obtain ⟨k,h⟩ := e.down
  simp [h] at hl

theorem dst_out : ¬e.side e.dst := fun h ↦ h (List.prefix_refl _)

theorem adj : (graph ω).Adj e.src e.dst := ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem other_side (f : Link ω) (hne : f ≠ e) : e.side f.src ↔ e.side f.dst := by
  apply not_congr
  apply e.same (Or.inl f.down)
  intro he
  rcases Sym2.eq_iff.mp he with h|h
  · apply hne
    obtain ⟨u,v,hc,hx⟩ := e
    obtain ⟨u',v',hc',hx'⟩ := f
    change u' = u ∧ v' = v at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  · obtain ⟨i,he⟩ := e.down
    obtain ⟨j,hf⟩ := f.down
    have le := congrArg List.length he
    have lf := congrArg List.length hf
    rw [h.1,h.2] at lf
    simp only [List.length_append,List.length_singleton] at le lf
    omega

theorem only_crossing {a b : Colon ω} (ha : e.side a) (hb : ¬e.side b)
    (h : (graph ω).Adj a b) : a = e.src ∧ b = e.dst := by
  obtain ⟨f,hf⟩ := h
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases he : f = e
    · subst f; exact ⟨rfl,rfl⟩
    · exact (hb ((e.other_side f he).mp ha)).elim
  · by_cases he : f = e
    · subst f; exact (e.dst_out ha).elim
    · exact (hb ((e.other_side f he).mpr ha)).elim

theorem unique (f : Link ω) (h : s(f.src,f.dst) = s(e.src,e.dst)) : f = e := by
  by_contra hn
  have hh := e.other_side f hn
  rcases Sym2.eq_iff.mp h with h|h <;> rw [h.1,h.2] at hh
  · exact e.dst_out (hh.mp e.src_in)
  · exact e.dst_out (hh.mpr e.src_in)

theorem bridge : (graph ω).IsBridge s(e.src,e.dst) := by
  have same_side {a b : Colon ω}
      (h : ((graph ω).deleteEdges {s(e.src,e.dst)}).Adj a b) :
      e.side a → e.side b := by
    intro ha
    by_contra hb
    obtain ⟨he,hne⟩ := deleteEdges_adj.mp h
    obtain ⟨rfl,rfl⟩ := e.only_crossing ha hb he
    exact hne rfl
  have h {a b : Colon ω}
      (hr : ((graph ω).deleteEdges {s(e.src,e.dst)}).Reachable a b) :
      e.side a → e.side b := by
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact id
    | cons ha q ih => exact ih ∘ same_side ha
  rw [isBridge_iff]
  exact fun hr ↦ e.dst_out (h hr e.src_in)

/-- Map the original surviving edge to the edge labelled by its
actual bond. Neither a second bond nor another colony may replace it. -/
def gamma : GammaEdge ω := by
  let x := position 0 ω.2 e.u.val
  let y := position 0 ω.2 e.v.val
  have hj : (x,y) ∈ joiningBonds e.src e.dst := tree_join (Or.inl e.down) e.ext
  have ha : (lattice d).Adj x y := by
    obtain ⟨i,hi⟩ := e.down
    unfold x y
    rw [hi]
    exact position_child_adj ..
  exact if h : Forward x y then ⟨((e.src,e.dst),x,y),hj,h⟩
    else ⟨((e.dst,e.src),y,x),reverse_join hj,(forward_or_reverse ha).resolve_left h⟩

theorem gamma_ends : s(e.gamma.val.1.1,e.gamma.val.1.2) = s(e.src,e.dst) := by
  dsimp only [gamma]
  split <;> first | rfl | rw [Sym2.eq_swap]

theorem gamma_bond : s(e.gamma.val.2.1,e.gamma.val.2.2) =
    s(position 0 ω.2 e.u.val,position 0 ω.2 e.v.val) := by
  dsimp only [gamma]
  split <;> first | rfl | rw [Sym2.eq_swap]

theorem gamma_injective : Function.Injective (gamma (ω := ω)) := by
  intro e f h
  apply f.unique
  rw [← e.gamma_ends,h,f.gamma_ends]

end Link

theorem is_tree (ω : SpatialSample d) : (graph ω).IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨_,from_root ω⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro a b ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact e.bridge
  · rw [Sym2.eq_swap]
    exact e.bridge

end BRW.Merged.Contracted
