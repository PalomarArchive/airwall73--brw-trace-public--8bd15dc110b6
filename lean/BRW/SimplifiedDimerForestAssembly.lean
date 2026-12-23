module

public import BRW.SimplifiedDimerForestPaths
public import BRW.SimplifiedDimerForestCharts
public import BRW.SimplifiedDimerGraphPairing

@[expose] public section

/-! Both ordinary marked tree diagrams reconstructed from a residual
undirected inventory. The far piece is oriented at its own formal
entrance, regardless of the bond that was cut. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer.NamedForestInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (F : NamedForestInventory hd n)

/-- A fully read ordinary branch below an actual rank of the rooted
forest, retaining the complete pooled table and mark subset at each node. -/
structure PieceShape (far : Bool) (i : F.Part far) where
  shape : BranchShape d
  entered : shape.enteredAt hd (tablePort hd (F.table i.val) (F.pieceEntrance far i)).inside (tablePort hd (F.table i.val) (F.pieceEntrance far i)).outside
  normal : shape.normalized
  compatible : shape.compatible hd
  closed : IsEmpty shape.Gaps
  nodes : shape.Nodes ≃ F.PieceBelow far i
  tables : ∀ u, shape.tableAt u=F.table (nodes u).val.val
  marked : ∀ u, shape.marksAt u=(F.marks (nodes u).val.val).val
  head : shape.firstRank (fun u ↦ (nodes u).val.val.val) (n+1)=i.val.val
  layout : shape.rankLayout (fun u ↦ (nodes u).val.val.val) (F.pieceEntrance far i) (n+1)

/-- Assemble a real colony and all of its outward subtrees without a
vacancy. Repeated physical ports use their distinct neighbour ranks. -/
def pieceAssemble (far : Bool) (i : F.Part far) (b : (k : F.PieceChildren far i) → F.PieceShape far k.val) : F.PieceShape far i := by
  let e := F.pieceExits far i
  let j : ↥(F.table i.val).2.1 := ⟨F.pieceEntrance far i,F.pieceEntrance_mem far i⟩
  let S := BranchShape.colony (F.table i.val) j (F.marks i.val) (fun l ↦ (b (e l)).shape)
  let raw := (Equiv.sigmaCongrLeft (β := fun k ↦ (b k).shape.Nodes) e).trans (Equiv.sigmaCongrRight (fun k ↦ (b k).nodes))
  let nodes : S.Nodes ≃ F.PieceBelow far i := (Equiv.optionCongr raw).trans (F.pieceBelowEquiv far i)
  refine ⟨S,⟨rfl,rfl⟩,⟨F.normalized _,fun l ↦ (b (e l)).normal⟩,?_,⟨fun ⟨l,g⟩ ↦ (b (e l)).closed.false g⟩,nodes,?_,?_,rfl,?_⟩
  · intro l
    let k := e l
    have key : k.val.val.val=l.val := F.pieceExits_rank far i l
    have back := (F.piece_child_path k).2
    have ent := (b k).entered
    rw [back] at ent
    have pair := F.reciprocal i.val k.val.val k.property.1
    refine ⟨(b k).shape.accepts_of_entered hd (tablePort hd (F.table i.val) l) ?_,(b k).compatible⟩
    have left : (tablePort hd (F.table i.val) k.val.val).inside=(tablePort hd (F.table k.val.val) i.val).outside := congrArg Prod.fst pair
    have right : (tablePort hd (F.table i.val) k.val.val).outside=(tablePort hd (F.table k.val.val) i.val).inside := congrArg Prod.snd pair
    rw [←key,left,right]
    exact ent
  · rintro (_ | ⟨l,u⟩)
    · rfl
    · exact (b (e l)).tables u
  · rintro (_ | ⟨l,u⟩)
    · rfl
    · exact (b (e l)).marked u
  · refine ⟨rfl,fun l ↦ ?_⟩
    let k := e l
    have back := (F.piece_child_path k).2
    refine ⟨(F.pieceExits_rank far i l).symm.trans (b k).head.symm,?_⟩
    change (b k).shape.rankLayout (fun u ↦ ((b k).nodes u).val.val.val) i.val.val (n+1)
    simpa only [back] using (b k).layout

/-- Orient every vertex of a residual component at its original
ordinary-tree root and recover its actual labels and physical incidences. -/
def buildPiece (F : NamedForestInventory hd n) (far : Bool) (i : F.Part far) : F.PieceShape far i :=
  F.pieceAssemble far i (fun k ↦ buildPiece F far k.val)
termination_by n-(F.piecePath far i).length
decreasing_by
  have len := (F.piecePath_unique far k.val).1.length_lt
  rw [(F.piece_child_path k).1,Walk.length_concat] at len ⊢
  simp only [Fintype.card_fin] at len
  omega

/-- The distinguished root of this ordinary component as an actual rank. -/
def firstRank (far : Bool) : F.Part far := ⟨F.pieceRoot far,.rfl⟩

/-- At a formal root every rank in the component is a descendant. -/
def pieceRootEquiv (far : Bool) : F.PieceBelow far (F.firstRank far) ≃ F.Part far := by
  have nil := ((F.piecePath_unique far (F.firstRank far)).2 Walk.nil Walk.IsPath.nil).symm
  refine ⟨Subtype.val,fun v ↦ ⟨v,?_⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [nil,←(F.piecePath far v).cons_tail_support]
  exact List.singleton_prefix_cons_iff.mpr rfl

/-- Both finite ordinary components together enumerate all the pooled
name ranks exactly once. -/
def piecesEquiv : F.Part false ⊕ F.Part true ≃ Fin n := by
  let get : F.Part false ⊕ F.Part true → Fin n := Sum.elim Subtype.val Subtype.val
  have disjoint (i : F.Part false) (j : F.Part true) (h : i.val=j.val) : False :=
    F.separate ((i.property.trans (h.symm ▸ j.property.symm)) : F.graph.Reachable F.root F.tip)
  apply Equiv.ofBijective get
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (disjoint i j h).elim
    · exact (disjoint j i h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro i; rcases F.cover i with h|h
    · exact ⟨.inl ⟨i,h⟩,rfl⟩
    · exact ⟨.inr ⟨i,h⟩,rfl⟩

/-- The complete two-ordinary-tree diagram associated with every residual
inventory at the prescribed formal sites. Both halves use their own
original entrance, including when a new join changes the far-side route. -/
def ordinaryDiagram (z : Site d) (ok : formalPlacement hd z F.root F.tip F.table) :
    ForestDiagram hd 0 z F.table (fun i ↦ (F.marks i).val) := by
  let b (s : Bool) := F.buildPiece s (F.firstRank s)
  let part (s : Bool) := (b s).nodes.trans (F.pieceRootEquiv s)
  let e := (Equiv.sumCongr (part false) (part true)).trans F.piecesEquiv
  have enter (s : Bool) : F.pieceEntrance s (F.firstRank s)=formalLabel n s := by simp [pieceEntrance,firstRank]
  have start (s : Bool) : (b s).shape.startsAt hd (if s then z else 0) := by
    have ent := (b s).entered
    rw [enter] at ent
    have site : (tablePort hd (F.table (F.firstRank s).val) (formalLabel n s)).inside=(if s then z else 0) := by
      cases s
      · exact congrArg Prod.fst ok.1
      · exact congrArg Prod.fst ok.2
    rw [site] at ent
    generalize eq : (b s).shape=S at ent ⊢
    cases S with | vacant => trivial | colony _ _ _ _ => exact ent.1.symm
  refine ⟨(b false).shape,(b true).shape,(b false).closed,(b true).closed,(b false).normal,(b true).normal,(b false).compatible,(b true).compatible,
    start false,start true,e.symm,?_,?_⟩
  · intro i; obtain ⟨v,rfl⟩ := e.surjective i; rw [e.symm_apply_apply]
    cases v with | inl u => exact (b false).tables u | inr u => exact (b true).tables u
  · intro i; obtain ⟨v,rfl⟩ := e.surjective i; rw [e.symm_apply_apply]
    cases v with | inl u => exact (b false).marked u | inr u => exact (b true).marked u

/-- Relative to the native two-independent-tree experiment, every legal
residual forest and every one of its physical joins have the same exact
pairing coefficient. The ordinary diagram is constructed on both components. -/
theorem actual_forest_pairing (F : NamedForestInventory hd n) (p : CriticalOffspring) (z : Site d)
    (ok : formalPlacement hd z F.root F.tip F.table) (q : F.Join) {B : Set (Fin n → Name)} (hm : MeasurableSet B) :
    let D := F.diagram z (formalRootPort hd).outside (formalExitDir hd) (congrArg Prod.fst ok.1) ok.2 q
    let O := F.ordinaryDiagram z ok
    ((endpointMeasure p z).prod ((nameLaw (List ℕ)).prod (seedLaw p hd))) (D.shape.namedShapeEvent hd D.gap (formalExitDir hd) D.order B)=
      (2*(d:ℝ≥0∞)*(epsilon p d:ℝ≥0∞)^2)*markedForestLaw p hd (markedForestEvent hd O.left O.right O.order B) :=
  F.pairing_probability p z _ _ (congrArg Prod.fst ok.1) ok.2 (F.ordinaryDiagram z ok) q hm

end BRW.Simplified.Dimer.NamedForestInventory
