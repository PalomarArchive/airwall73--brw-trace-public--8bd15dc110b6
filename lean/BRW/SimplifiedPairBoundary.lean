module

public import BRW.SimplifiedNamedPairing

@[expose] public section

/-! A pair in a completed matching that crosses between the two ordinary
components uses two sterile leaves. The marked leaf of each complete
ordinary input then determines a unique plane prefix. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical
namespace BRW.Simplified

variable [ambientStar : StarDimension]
open Cut

/-- Whenever a terminal comes from an edge to a star, its other end is a true partner. -/
theorem terminal_has_partner {T : Set (List ℕ)} (t : Terminal T) (h : IsStar T t.val.1) :
    ∃ u, TruePair t u := by
  cases hb : t.val.2 with
  | false => exact ⟨childTerminal t.property.1 h,rfl,by simp [childTerminal,hb]⟩
  | true => exact ⟨parentTerminal t.property.1,rfl,by simp [parentTerminal,hb]⟩

/-- Every selected pair between different edge addresses uses two unpaired parent terminals pointing towards sterile particles. -/
theorem selected_leaves {d : ℕ} {T : Set (List ℕ)} {S : List ℕ → Site d} (hf : ∀ b, (bondTerminals T S b).Finite)
    {M : BondDraw T S} {b} {q : LeftTerminal T S b × RightTerminal T S b} (hq : q∈M b)
    (hm : Shearer.IsMatching (M b)) (ht : treeTruePairs T S hf b⊆M b) (hd : q.1.val.val.1≠q.2.val.val.1) :
    (q.1.val.val.2=false ∧ ¬IsStar T q.1.val.val.1) ∧ (q.2.val.val.2=false ∧ ¬IsStar T q.2.val.val.1) := by
  let _ := leftTerminalFintype T S b (hf b)
  let _ := rightTerminalFintype T S b (hf b)
  have opposite := bondSides_opposite q.1 q.2
  have hn : ¬TruePair q.1.val q.2.val := fun h ↦ hd h.1
  have hl : ¬IsStar T q.1.val.val.1 := by
    intro hs
    obtain ⟨u,hu⟩ := terminal_has_partner _ hs
    have hsite := (hu.opposite S).2.2.symm.trans opposite.2.2
    let r : RightTerminal T S b := ⟨u,(hu.opposite S).bond_eq S |>.symm.trans q.1.property.1,fun h ↦ q.2.property.2 (hsite.symm.trans h)⟩
    have hp : (q.1,r)∈treeTruePairs T S hf b := (mem_bondTruePairs ..).mpr hu
    have he : (q.1,r)=q := hm.1 (ht hp) hq rfl
    exact hn ((congrArg (fun x : LeftTerminal T S b × RightTerminal T S b ↦ x.2.val) he) ▸ hu)
  have hr : ¬IsStar T q.2.val.val.1 := by
    intro hs
    obtain ⟨u,hu⟩ := terminal_has_partner _ hs
    have hsite := (hu.opposite S).2.2.symm.trans opposite.2.1.symm
    let l : LeftTerminal T S b := ⟨u,(hu.opposite S).bond_eq S |>.symm.trans q.2.property.1,hsite.trans q.1.property.2⟩
    have hp : (l,q.2)∈treeTruePairs T S hf b := (mem_bondTruePairs ..).mpr hu.symm
    have he : (l,q.2)=q := hm.2 (ht hp) hq rfl
    exact hn ((congrArg (fun x : LeftTerminal T S b × RightTerminal T S b ↦ x.1.val) he) ▸ hu.symm)
  exact ⟨⟨Bool.eq_false_iff.mpr (fun hh ↦ hl (q.1.val.property.2 hh)),hl⟩,
    ⟨Bool.eq_false_iff.mpr (fun hh ↦ hr (q.2.val.property.2 hh)),hr⟩⟩

/-- In a tagged complete ordinary component, a terminal pointing to a nonstar has the address of a real nonroot sterile leaf. -/
theorem tagged_leaf {T : Set (List ℕ)} (t : Terminal T) {k : ℕ} {w : List ℕ} (hw : t.val.1=k::w)
    (hn : ¬IsStar T t.val.1) (hr : []∉T) (X : Ord.Sample starDim)
    (hT : ∀ v, k::v∈T ↔ v∈ordinaryTree X.1) : OrdinaryLeaf X w := by
  have he := t.property.1
  rw [hw] at he hn
  refine ⟨fun hh ↦ hr (by simpa [hh] using he.2.2),(hT _).mp he.2.1,?_⟩
  by_contra! hp
  exact hn (.inr ⟨0,(hT _).mpr ((child_mem_ordinaryTree ..).mpr ⟨(hT _).mp he.2.1,Nat.pos_of_ne_zero hp⟩)⟩)

/-- For almost every completed pooled matching, every near-to-far edge selects unique actual ordinary prefixes on both sides by its two child addresses. -/
theorem crossing_prefixes {z : Site starDim} (c f : SpatialCutPrefix) {X Y : Ord.Sample starDim} (hX : X∈c.ordinaryEvent) (hY : Y∈f.ordinaryEvent) :
    ∀ᵐ M ∂treeCompletionLaw _ _ (pooled_finite z c f), ∀ b, ∀ q∈M b, ∀ u v : List ℕ,
      ((q.1.val.val.1=0::u ∧ q.2.val.val.1=1::v) ∨ (q.2.val.val.1=0::u ∧ q.1.val.val.1=1::v)) →
      ∃! i : SpatialCutPrefix × SpatialCutPrefix,
        (i.1.1.exitWord=u ∧ X∈i.1.ordinaryEvent) ∧ (i.2.1.exitWord=v ∧ Y∈i.2.ordinaryEvent) := by
  let T : Set (List ℕ) := pooledVertices c f
  have h0 : []∉T := by simp [T,pooledVertices]
  have hnear w : 0::w∈T ↔ w∈ordinaryTree X.1 := ((pooled_mem ..).1).trans (Set.ext_iff.mp (c.ordinaryEvent_tree hX) w).symm
  have hfar w : 1::w∈T ↔ w∈ordinaryTree Y.1 := ((pooled_mem ..).2).trans (Set.ext_iff.mp (f.ordinaryEvent_tree hY) w).symm
  have fin (a : SpatialCutPrefix) {Z : Ord.Sample starDim} (hZ : Z∈a.ordinaryEvent) : (ordinaryTree Z.1 : Set (List ℕ)).Finite := by
    rw [a.ordinaryEvent_tree hZ,a.tree_vertices]
    exact a.1.parents.finite_toSet.union (Set.finite_singleton _)
  filter_upwards [treeCompletion_good _ _ (pooled_finite z c f)] with M hm b q hq u v hpair
  have hd : q.1.val.val.1≠q.2.val.val.1 := by rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]
  have hl := selected_leaves (pooled_finite z c f) hq (hm b).1 (hm b).2 hd
  have hx : OrdinaryLeaf X u ∧ OrdinaryLeaf Y v := by
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨tagged_leaf q.1.val ha hl.1.2 h0 X hnear,tagged_leaf q.2.val hb hl.2.2 h0 Y hfar⟩
    · exact ⟨tagged_leaf q.2.val ha hl.2.2 h0 X hnear,tagged_leaf q.1.val hb hl.1.2 h0 Y hfar⟩
  obtain ⟨a,ha,hua⟩ := SpatialCutPrefix.existsUnique_ordinary X hx.1 (fin c hX)
  obtain ⟨b,hb,hub⟩ := SpatialCutPrefix.existsUnique_ordinary Y hx.2 (fin f hY)
  exact ⟨(a,b),⟨ha,hb⟩,fun i hi ↦ Prod.ext (hua _ hi.1) (hub _ hi.2)⟩

end BRW.Simplified
