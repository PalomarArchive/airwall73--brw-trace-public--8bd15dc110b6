module

public import BRW.MergedColonyRay
public import BRW.MergedNamedEdges

@[expose] public section

/-! The component in the tree of colonies is the image of the
genealogical root side. This identifies the side used in (7.4)
with the graph-theoretic deletion, including all internal steps. -/

noncomputable section
open SimpleGraph LatticeProb
namespace BRW.Merged.Contracted
open Simplified.Dimer Colonies
variable {d : ℕ} [NeZero d] {ω : SpatialSample d}

theorem Link.component (e : Link ω) (C : Colon ω) :
    ((graph ω).deleteEdges {s(e.src,e.dst)}).Reachable (gammaRoot ω) C ↔ e.side C := by
  constructor
  · have aux {A B : Colon ω} (q : ((graph ω).deleteEdges {s(e.src,e.dst)}).Walk A B) :
        e.side A → e.side B := by
      induction q with
      | nil => exact id
      | cons h q ih =>
        intro ha
        apply ih
        by_contra hb
        have ⟨he,hn⟩ := deleteEdges_adj.mp h
        obtain ⟨rfl,rfl⟩ := e.only_crossing ha hb he
        exact hn rfl
    rintro ⟨q⟩
    apply aux q
    change ¬ e.v.val <+: []
    intro hh
    obtain ⟨i,hi⟩ := e.down
    have := hh.length_le
    simp [hi] at this
  · induction C using Quot.inductionOn with
    | _ t =>
      obtain ⟨w,hw⟩ := t
      change ¬ e.v.val <+: w → _
      induction w using List.reverseRecOn with
      | nil => exact fun _ ↦ Reachable.rfl
      | append_singleton w k ih =>
        intro hv
        have hu := Descriptive.Tree.mem_of_append hw
        let u : Particle ω.1 := ⟨w,hu⟩
        let v : Particle ω.1 := ⟨w ++ [k],hw⟩
        have hp : ¬ e.v.val <+: w := fun h ↦ hv (h.trans (List.prefix_append _ _))
        apply (ih hu hp).trans
        change ((graph ω).deleteEdges {s(e.src,e.dst)}).Reachable
          (colonyOf 0 ω u) (colonyOf 0 ω v)
        by_cases he : colonyOf 0 ω u = colonyOf 0 ω v
        · rw [he]
        let f : Link ω := ⟨u,v,⟨k,rfl⟩,he⟩
        refine Adj.reachable (deleteEdges_adj.mpr ⟨f.adj,?_⟩)
        intro heq
        have hh : f = e := e.unique f heq
        have hs : e.side f.dst := hv
        exact e.dst_out (hh ▸ hs)

variable (Z : MarkedInput d) {n : ℕ}

def rayLink (h : externalRayStep Z.1 n) : Link Z.1 :=
  crossing Z.1 n (fun he ↦ h (congrArg (colonyBase 0 Z.1) he))

theorem named_component (h : externalRayStep Z.1 n) :
    let e := rayLink Z h
    rayRootNames Z n = nameAt Z '' {C | ((graph Z.1).deleteEdges
      {s(e.src,e.dst)}).Reachable (gammaRoot Z.1) C} := by
  dsimp only
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨w,⟨hw,hp⟩,rfl⟩,rfl⟩
    exact ⟨colonyOf 0 Z.1 ⟨w,hw⟩,((rayLink Z h).component _).mpr hp,rfl⟩
  · rintro _ ⟨C,hC,rfl⟩
    have hs := ((rayLink Z h).component C).mp hC
    clear hC
    induction C using Quot.inductionOn with
    | _ u => exact ⟨_,⟨u.val,⟨u.property,hs⟩,rfl⟩,rfl⟩

end BRW.Merged.Contracted
