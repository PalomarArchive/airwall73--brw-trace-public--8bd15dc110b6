module

public import BRW.MergedPortLaw

@[expose] public section

/-! Projection of one coupled draw to the two public observations.
Every earlier root side and every actual named edge on the finite path
are literally the same as in the infinite draw. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged.Ports
open Simplified Cut
variable [ambientStar : StarDimension] {ω : SpatialSample starDim} {n : ℕ}

def before (ω : SpatialSample starDim) (n : ℕ) (X : Mix ω n) :=
  (G ω n).observe (vacantSpineStar ω n 0 (Nat.zero_le _)) (short X)

def after (ω : SpatialSample starDim) (n : ℕ) (X : Mix ω n) :=
  observeDraw (site ω) (show [] ∈ T ω from root_mem_ordinaryTree _) X.1 (long X).2

def test (ω : SpatialSample starDim) (Y : TreeNames (T ω) × BondDraw (T ω) (site ω))
    (i : ℕ) : TestInput :=
  ⟨observeDraw (site ω) (show [] ∈ T ω from root_mem_ordinaryTree _) Y.1 Y.2,
    kestenRootSide ω.1 Y.1 i,namedSpineEdge ω Y.1 i⟩

theorem record (X : Mix ω n) (q : (G ω n).Ends) :
    (G ω n).record (short X).1 q = namedTerminal (site ω) X.1 (toPort q) := by
  have he : (toPort q).carrier =
      toStar (ω := ω) (n := n) ⟨q.val.1,q.property.1,q.property.2.2.1⟩ :=
    Subtype.ext (port_owner q)
  rw [namedTerminal,Terminal.site,he,toward,address_toPort]
  rfl

theorem first (i : Fin n) : toPort (vacantSpineEnds ω n i).1 = spineParentTerminal ω.1 i := by
  apply address_injective ω
  rw [address_toPort]
  apply Prod.ext
  · rw [address_owner,spineParentTerminal_carrier]
    rfl
  · rw [address_neighbour]
    rfl

theorem second (i : Fin n) : toPort (vacantSpineEnds ω n i).2 = spineChildTerminal ω.1 i := by
  apply address_injective ω
  rw [address_toPort]
  apply Prod.ext
  · rw [address_owner,spineChildTerminal_carrier]
    rfl
  · rw [address_neighbour]
    change spine ω.1 i.val = (spine ω.1 (i.val+1)).dropLast
    rw [spine,List.dropLast_concat]

theorem same_edge (X : Mix ω n) (i : Fin n) :
    (vacantRayTest ω n i (short X)).edge = (test ω (long X) i).edge := by
  dsimp only [vacantRayTest,test,namedSpineEdge]
  rw [record,record,first,second]
  rfl

theorem same_side (X : Mix ω n) (i : Fin n) :
    (vacantRayTest ω n i (short X)).rootSide = (test ω (long X) i).rootSide := by
  ext a
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨toStar u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    let v : (G ω n).Stars :=
      ⟨u.val,⟨u.property.1,fun hp ↦ hu ((spine_prefix _ (Nat.succ_le_succ i.isLt.le)).trans hp)⟩,
        (positive (ω := ω) u.property.1).mp u.property.2⟩
    exact ⟨v,hu,rfl⟩

theorem same_root (X : Mix ω n) : (before ω n X).root = (after ω n X).root := rfl

theorem stars_subset (X : Mix ω n) : (before ω n X).stars ⊆ (after ω n X).stars := by
  rintro _ ⟨v,rfl⟩
  exact ⟨toStar v,rfl⟩

theorem ports_subset (X : Mix ω n) : (before ω n X).terminals ⊆ (after ω n X).terminals := by
  rintro _ ⟨q,rfl⟩
  exact ⟨toPort q,(record X q).symm⟩

theorem Covered.ports {b : Bond} (h : Covered ω n b) (X : Mix ω n) :
    (before ω n X).terminalsOn b = (after ω n X).terminalsOn b := by
  refine Set.Subset.antisymm (fun _ he ↦ ⟨ports_subset X he.1,he.2⟩) ?_
  rintro _ ⟨⟨u,rfl⟩,hu⟩
  obtain ⟨q,rfl⟩ := h.surj u ((namedTerminal_bond (site ω) X.1 u).symm.trans hu)
  exact ⟨⟨q,record X q⟩,hu⟩

end BRW.Merged.Ports
