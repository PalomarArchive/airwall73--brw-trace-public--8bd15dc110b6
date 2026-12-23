module

public import BRW.SimplifiedDimerOutgoing
public import BRW.SimplifiedDimerEndpointProbability
public import BRW.SimplifiedDimerLayout

@[expose] public section

/-! Building a prescribed marked colony shape on an entire finite
undirected inventory after a change of entrance. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer.NamedTreeInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (T : NamedTreeInventory hd n)

/-- The unique possible hidden slot below a colony is indexed by the tip vertex, when that vertex belongs to its descendant set. -/
abbrev TipBelow (i : Fin n) := {u : T.Below i // u.val=T.tip}

/-- The subdivision of the descendant set restricts to the actual location of the hidden slot at the tip. -/
def tipEquiv (i : Fin n) : ((k : T.Children i) × T.TipBelow k.val) ⊕ PLift (i=T.tip) ≃ T.TipBelow i := by
  let e := T.belowEquiv i
  let f : ((k : T.Children i) × T.TipBelow k.val) ⊕ PLift (i=T.tip) → T.TipBelow i
    | .inl ⟨k,u⟩ => ⟨e (some ⟨k,u.val⟩),u.property⟩
    | .inr h => ⟨e none,h.down⟩
  have ss : Subsingleton (T.TipBelow i) := ⟨fun u v ↦ Subtype.ext (Subtype.ext (u.property.trans v.property.symm))⟩
  let enc : ((k : T.Children i) × T.TipBelow k.val) ⊕ PLift (i=T.tip) → Option ((k : T.Children i) × T.Below k.val)
    | .inl ⟨k,u⟩ => some ⟨k,u.val⟩
    | .inr _ => none
  have inject : Function.Injective enc := by
    rintro (⟨a,u⟩ | ⟨ha⟩) (⟨b,v⟩ | ⟨hb⟩) eq
    · obtain ⟨rfl,h⟩ := Sigma.mk.inj (Option.some.inj eq); obtain rfl := Subtype.ext (eq_of_heq h); rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have same (x) : (f x).val=e (enc x) := by cases x with | inl u => cases u; rfl | inr h => rfl
  apply Equiv.ofBijective f
  refine ⟨fun {_ _} h ↦ inject (e.injective ((same _).symm.trans ((congrArg Subtype.val h).trans (same _)))),?_⟩
  intro u; obtain ⟨v,hv⟩ := e.surjective u.val
  cases v with
  | none => exact ⟨.inr ⟨(congrArg Subtype.val hv).trans u.property⟩,ss.elim ..⟩
  | some v =>
    obtain ⟨k,v⟩ := v
    exact ⟨.inl ⟨k,⟨v,(congrArg Subtype.val hv).trans u.property⟩⟩,ss.elim ..⟩

/-- A finite shape representing the actual descendant set at one orientation of the undirected inventory. Every surviving vertex keeps its table and marks, and the formal slot keeps its position. -/
structure Built (i : Fin n) where
  shape : BranchShape d
  entrance : shape.enteredAt hd (tablePort hd (T.table i) (T.entrance i)).inside (tablePort hd (T.table i) (T.entrance i)).outside
  normal : shape.normalized
  consistent : shape.compatible hd
  nodes : shape.Nodes ≃ T.Below i
  tables : ∀ u, shape.tableAt u=T.table (nodes u).val
  marked : ∀ u, shape.marksAt u=(T.marks (nodes u).val).val
  gaps : shape.Gaps ≃ T.TipBelow i
  bond : ∀ u incoming, shape.gapBond hd incoming u=((tablePort hd (T.table T.tip) (n+1)).inside,(tablePort hd (T.table T.tip) (n+1)).outside)
  depth : ∀ u, 1 ≤ shape.gapDepth u ∧ (i≠T.tip → 2 ≤ shape.gapDepth u)
  rootRank : shape.firstRank (fun u ↦ (nodes u).val.val) (n+1)=i.val
  layout : shape.rankLayout (fun u ↦ (nodes u).val.val) (T.entrance i) (n+1)

/-- At each outgoing row the newly oriented subshape is the already built child, or a single vacancy at the formal tip. -/
def branches {i : Fin n} (b : (k : T.Children i) → T.Built k.val) : T.Children i ⊕ PLift (i=T.tip) → BranchShape d :=
  Sum.elim (fun k ↦ (b k).shape) (fun _ ↦ .vacant)

/-- Assemble the marked subtree at one colony from the subtrees of its real outward neighbours. -/
def assemble (i : Fin n) (b : (k : T.Children i) → T.Built k.val) : T.Built i := by
  let e := T.outEquiv i
  let ch := T.branches b
  let j : ↥(T.table i).2.1 := ⟨T.entrance i,T.entrance_mem i⟩
  let S := BranchShape.colony (T.table i) j (T.marks i) (fun l ↦ ch (e l))
  let _ : IsEmpty ((h : PLift (i=T.tip)) × (ch (.inr h)).Nodes) := ⟨fun ⟨_,u⟩ ↦ Empty.elim u⟩
  let rawNodes := (Equiv.sumSigmaDistrib (fun v ↦ (ch v).Nodes)).trans ((Equiv.sumEmpty _ _).trans (Equiv.sigmaCongrRight (fun k ↦ (b k).nodes)))
  let childNodes := (Equiv.sigmaCongrLeft (β := fun v ↦ (ch v).Nodes) e).trans rawNodes
  let nodes : S.Nodes ≃ T.Below i := (Equiv.optionCongr childNodes).trans (T.belowEquiv i)
  let vacant : ((h : PLift (i=T.tip)) × (ch (.inr h)).Gaps) ≃ PLift (i=T.tip) :=
    ⟨Sigma.fst,fun h ↦ ⟨h,()⟩,fun ⟨_,()⟩ ↦ rfl,fun _ ↦ rfl⟩
  let gaps : S.Gaps ≃ T.TipBelow i := (Equiv.sigmaCongrLeft (β := fun v ↦ (ch v).Gaps) e).trans
    ((Equiv.sumSigmaDistrib (fun v ↦ (ch v).Gaps)).trans ((Equiv.sumCongr (Equiv.sigmaCongrRight (fun k ↦ (b k).gaps)) vacant).trans (T.tipEquiv i)))
  refine ⟨S,⟨rfl,rfl⟩,⟨T.normalized i,?_⟩,?_,nodes,?_,?_,gaps,?_,?_,rfl,?_⟩
  · intro l
    have norm (k) : (ch k).normalized := by cases k with | inl k => exact (b k).normal | inr _ => trivial
    exact norm (e l)
  · intro l
    have pair (s : T.Children i ⊕ PLift (i=T.tip)) (k : ℕ) (key : k=s.elim (fun k ↦ k.val.val) (fun _ ↦ n+1)) :
        (ch s).accepts (tablePort hd (T.table i) k) hd ∧ (ch s).compatible hd := by
      cases s with
      | inr _ => exact ⟨trivial,trivial⟩
      | inl q =>
        change k=q.val.val at key; subst k
        have recp := T.reciprocal i q q.property.1
        have ent := (b q).entrance
        rw [(T.path_child i q q.property.1 q.property.2).2] at ent
        have h₁ : (tablePort hd (T.table i) q).inside=(tablePort hd (T.table q) i).outside := congrArg Prod.fst recp
        have h₂ : (tablePort hd (T.table i) q).outside=(tablePort hd (T.table q) i).inside := congrArg Prod.snd recp
        exact ⟨(b q).shape.accepts_of_entered hd _ (by rw [h₁,h₂]; exact ent),(b q).consistent⟩
    exact pair (e l) l (T.out_rank i l)
  · rintro (_ | ⟨l,u⟩)
    · rfl
    · have row (k) (w : (ch k).Nodes) : (ch k).tableAt w=T.table ((T.belowEquiv i) (some (rawNodes ⟨k,w⟩))).val := by
        cases k with
        | inl k => exact (b k).tables w
        | inr _ => exact Empty.elim w
      exact row (e l) u
  · rintro (_ | ⟨l,u⟩)
    · rfl
    · have row (k) (w : (ch k).Nodes) : (ch k).marksAt w=(T.marks ((T.belowEquiv i) (some (rawNodes ⟨k,w⟩))).val).val := by
        cases k with
        | inl k => exact (b k).marked w
        | inr _ => exact Empty.elim w
      exact row (e l) u
  · rintro ⟨l,u⟩ incoming
    have physical (s : T.Children i ⊕ PLift (i=T.tip)) (u : (ch s).Gaps) (k : ℕ) (key : k=s.elim (fun q ↦ q.val.val) (fun _ ↦ n+1)) :
        (ch s).gapBond hd ((tablePort hd (T.table i) k).inside,(tablePort hd (T.table i) k).outside) u=
          ((tablePort hd (T.table T.tip) (n+1)).inside,(tablePort hd (T.table T.tip) (n+1)).outside) := by
      cases s with
      | inl q => exact (b q).bond u _
      | inr h =>
        change k=n+1 at key
        change ((tablePort hd (T.table i) k).inside,(tablePort hd (T.table i) k).outside)=_
        rw [key,h.down]
    exact physical (e l) u l (T.out_rank i l)
  · rintro ⟨l,u⟩
    have lower (s : T.Children i ⊕ PLift (i=T.tip)) (v : (ch s).Gaps) :
        1≤(ch s).gapDepth v+1 ∧ (i≠T.tip → 2≤(ch s).gapDepth v+1) := by
      cases s with
      | inl k => exact ⟨by omega,fun _ ↦ Nat.succ_le_succ ((b k).depth v).1⟩
      | inr h => exact ⟨by omega,fun hn ↦ (hn h.down).elim⟩
    exact lower (e l) u

  · refine ⟨rfl,?_⟩; intro l
    have labels (s : T.Children i ⊕ PLift (i=T.tip)) (k : ℕ) (key : k=s.elim (fun q ↦ q.val.val) (fun _ ↦ n+1)) :
        let rank := fun u : (ch s).Nodes ↦ ((T.belowEquiv i) (some (rawNodes ⟨s,u⟩))).val.val
        k=(ch s).firstRank rank (n+1) ∧ (ch s).rankLayout rank i.val (n+1) := by
      cases s with
      | inr h => exact ⟨key,trivial⟩
      | inl q =>
        have ent := (T.path_child i q q.property.1 q.property.2).2
        exact ⟨key.trans (b q).rootRank.symm,ent ▸ (b q).layout⟩
    exact labels (e l) l (T.out_rank i l)

/-- Every finite inventory has an actual rooted marked shape, after any rerooting of the far component. -/
def build (T : NamedTreeInventory hd n) (i : Fin n) : T.Built i :=
  T.assemble i (fun k ↦ build T k.val)
termination_by n-(T.path i).length
decreasing_by
  have len := (T.path_unique k.val).1.length_lt
  rw [(T.path_child i k k.property.1 k.property.2).1,Walk.length_concat] at len ⊢
  simp only [Fintype.card_fin] at len
  omega

end BRW.Simplified.Dimer.NamedTreeInventory
