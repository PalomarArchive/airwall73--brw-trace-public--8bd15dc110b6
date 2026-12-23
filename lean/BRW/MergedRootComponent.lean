module

public import BRW.MergedOrderedTree
public import BRW.SimplifiedEndpointRayTest

@[expose] public section

/-! Dec23 §4.3. Identify the address cut used by both experiments with
the actual root component in the graph of true pairs. This also covers
the final step into the owner of the vacant slot. -/

noncomputable section
open SimpleGraph
namespace BRW.Merged.Words
variable {T : Words}

theorem root_component (hr : [] ∈ T) (hT : Closed T) {u v : T} (h : Child u v)
    (x : T) :
    ((graph T).deleteEdges {s(u,v)}).Reachable ⟨[],hr⟩ x ↔ ¬ v.val <+: x.val := by
  constructor
  · intro hw hp
    have hl := ((separates h hw).mpr hp).length_le
    obtain ⟨i,hi⟩ := h
    simp [hi] at hl
  · obtain ⟨w,hw⟩ := x
    change ¬ v.val <+: w → _
    induction w using List.reverseRecOn with
    | nil => exact fun _ ↦ Reachable.rfl
    | append_singleton w j ih =>
      intro hn
      have hn' : ¬ v.val <+: w := fun hp ↦ hn (hp.trans (List.prefix_append _ _))
      have hp := hT w j hw
      refine (ih hp hn').trans (Adj.reachable ?_)
      refine deleteEdges_adj.mpr ⟨Or.inl ⟨j,rfl⟩,?_⟩
      intro he
      change s((⟨w,hp⟩ : T),⟨w ++ [j],hw⟩) = s(u,v) at he
      rcases Sym2.eq_iff.mp he with he|he
      · exact hn (by rw [← he.2])
      · exact hn' (by rw [← he.1])

theorem infinite_component (g : KestenSample) (n : ℕ) (x : Star (kestenTree g)) :
    x ∈ rootSideStars g n ↔
      ((graph (stars (kestenTree g))).deleteEdges
        {s((spineParentTerminal g n).carrier,(spineChildTerminal g n).carrier)}).Reachable
        (rootStar (root_mem_ordinaryTree (kestenDegree g))) x := by
  apply Iff.symm
  apply root_component _ (closed_stars (ordinary_closed _))
  refine ⟨(g.1 n).2.val,?_⟩
  rw [spineChildTerminal_carrier,spineParentTerminal_carrier,spine]

variable [ambientStar : StarDimension]
open Simplified

def retained (ω : SpatialSample starDim) (n : ℕ) : Words :=
  {w | w ∈ (vacantNetwork ω n).vertices ∧ (vacantNetwork ω n).positive w}

theorem retained_closed (ω : SpatialSample starDim) (n : ℕ) : Closed (retained ω n) := by
  rintro w i ⟨⟨hw,hn⟩,_⟩
  obtain ⟨hp,hi⟩ := (child_mem_ordinaryTree (kestenDegree ω.1) w i).mp hw
  exact ⟨⟨hp,fun he ↦ hn (he.trans (List.prefix_append _ _))⟩,Nat.zero_lt_of_lt hi⟩

theorem finite_component (ω : SpatialSample starDim) (n : ℕ) (i : Fin n)
    (x : (vacantNetwork ω n).Stars) :
    (¬ spine ω.1 (i.val+1) <+: x.val) ↔
      ((graph (retained ω n)).deleteEdges
        {s(vacantSpineStar ω n i.val i.isLt.le,vacantSpineStar ω n (i.val+1) i.isLt)}).Reachable
        (vacantSpineStar ω n 0 (Nat.zero_le _)) x := by
  apply Iff.symm
  apply root_component _ (retained_closed ω n)
  exact ⟨(ω.1.1 i.val).2.val,rfl⟩

end BRW.Merged.Words
