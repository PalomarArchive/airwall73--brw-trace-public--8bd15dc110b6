module

public import BRW.SimplifiedDimerFiniteExchange
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Cutting and rejoining on the finite named colony genealogy. The two
formal incidences distinguish the components. A join records its physical
bond separately, including when the same two colonies have two bonds. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d n : ℕ} [NeZero d]

/-- The root-side names in the residual forest, computed by graph reachability after deletion. -/
def cutIndices (F : SimpleGraph (Fin n)) (root : Fin n) : Finset (Fin n) := univ.filter (F.Reachable root)

/-- An oriented distinguished tree edge with its physical bond. Deleting it gives the specified forest; the two formal incidences prescribe the orientation. -/
@[ext] structure TreeRejoin (T : Fin n → Table d) (F : SimpleGraph (Fin n)) (root tip : Fin n) where
  tree : SimpleGraph (Fin n)
  near : Fin n
  far : Fin n
  physical : Site d × Site d
  tree_valid : tree.IsTree
  adjacent : tree.Adj near far
  bond_mem : physical∈bonds (T near).1 (T far).1
  deletion : tree.deleteEdges {s(near,far)}=F
  near_reached : F.Reachable root near
  far_reached : F.Reachable tip far

/-- Removing any single edge from a connected tree leaves every vertex reachable from one of the two distinguished components, when its ends are in those components. -/
theorem TreeRejoin.cover {T : Fin n → Table d} {F : SimpleGraph (Fin n)} {root tip : Fin n}
    (u : TreeRejoin T F root tip) (x : Fin n) : F.Reachable root x ∨ F.Reachable tip x := by
  have hw := u.tree_valid.connected.preconnected root x
  rw [reachable_iff_reflTransGen] at hw
  induction hw with
  | refl => exact .inl .rfl
  | @tail a b _ h ih =>
    by_cases he : s(a,b)=s(u.near,u.far)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact .inr u.far_reached
      · exact .inl u.near_reached
    · have hadj : F.Adj a b := u.deletion ▸ (show (u.tree.deleteEdges {s(u.near,u.far)}).Adj a b from deleteEdges_adj.mpr ⟨h,he⟩)
      exact ih.imp (fun t ↦ t.trans hadj.reachable) (fun t ↦ t.trans hadj.reachable)

/-- Deleting the distinguished edge of a tree puts the root and the formal exit in genuinely different components. -/
theorem TreeRejoin.separates {T : Fin n → Table d} {F : SimpleGraph (Fin n)} {root tip : Fin n}
    (u : TreeRejoin T F root tip) : ¬F.Reachable root tip := by
  have h := isAcyclic_iff_forall_isBridge.mp u.tree_valid.isAcyclic (e := s(u.near,u.far)) u.adjacent
  have hn := isBridge_iff.mp h
  rw [u.deletion] at hn
  exact fun rt ↦ hn ((u.near_reached.symm.trans rt).trans u.far_reached)

/-- Inserting a physical boundary bond into a two-component forest is inverse to cutting a distinguished root-to-exit edge of an entire named tree. -/
def treeRejoinEquiv (T : Fin n → Table d) (F : SimpleGraph (Fin n)) (root tip : Fin n)
    (hF : F.IsAcyclic) (sep : ¬F.Reachable root tip) (cover : ∀ x, F.Reachable root x ∨ F.Reachable tip x) :
    BoundaryJoin T (cutIndices F root) ≃ TreeRejoin T F root tip := by
  let A := cutIndices F root
  have inside (i) : i∈A ↔ F.Reachable root i := by simp [A,cutIndices]
  let insertEdge (q : BoundaryJoin T A) : TreeRejoin T F root tip := by
    let l := q.1.val
    let r := q.2.1.val
    have hl : F.Reachable root l := (inside l).mp q.1.property
    have hn : ¬F.Reachable root r := fun h ↦ (mem_sdiff.mp q.2.1.property).2 ((inside r).mpr h)
    have hr : F.Reachable tip r := (cover r).resolve_left hn
    have hnr : ¬F.Reachable l r := fun h ↦ hn (hl.trans h)
    have hne : l≠r := fun h ↦ hn (h ▸ hl)
    let G := F ⊔ edge l r
    have newAdj : G.Adj l r := Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩)
    have path : G.Reachable root tip := ((hl.mono le_sup_left).trans newAdj.reachable).trans (hr.symm.mono le_sup_left)
    have reaches (v) : G.Reachable root v := (cover v).elim (fun h ↦ h.mono le_sup_left) (fun h ↦ path.trans (h.mono le_sup_left))
    refine ⟨G,l,r,q.2.2.val,(isTree_iff G).mpr ⟨(connected_iff_exists_forall_reachable G).mpr ⟨root,reaches⟩,hF.sup_edge_of_not_reachable hnr⟩,newAdj,q.2.2.property,?_,hl,hr⟩
    have hna : ¬F.Adj l r := fun h ↦ hnr h.reachable
    simp [G,deleteEdges_sup,hna]
  let cut (u : TreeRejoin T F root tip) : BoundaryJoin T A :=
    ⟨⟨u.near,(inside _).mpr u.near_reached⟩,⟨u.far,mem_sdiff.mpr ⟨mem_univ _,fun h ↦ sep (((inside _).mp h).trans u.far_reached.symm)⟩⟩,⟨u.physical,u.bond_mem⟩⟩
  refine ⟨insertEdge,cut,fun _ ↦ rfl,fun u ↦ ?_⟩
  apply TreeRejoin.ext
  · change F ⊔ edge u.near u.far=u.tree
    refine (congrArg (· ⊔ edge u.near u.far) u.deletion.symm).trans ?_
    change (u.tree \ edge u.near u.far) ⊔ edge u.near u.far=u.tree
    rw [sdiff_sup_self,sup_eq_left.mpr ((edge_le_iff u.tree).mpr (.inr u.adjacent))]
  all_goals rfl

/-- The selected edge is present on every path from the formal root to the formal exit. -/
theorem TreeRejoin.on_path {T : Fin n → Table d} {F : SimpleGraph (Fin n)} {root tip : Fin n}
    (u : TreeRejoin T F root tip) (w : u.tree.Walk root tip) : s(u.near,u.far)∈w.edges :=
  w.mem_edges_of_not_reachable_deleteEdges (u.deletion.symm ▸ u.separates)

end BRW.Simplified.Dimer
