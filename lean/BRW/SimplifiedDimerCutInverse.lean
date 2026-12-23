module

public import BRW.SimplifiedDimerRankedCut

@[expose] public section

/-! Inverses for cutting and rejoining the complete marked inventories,
with the formal root and exit still present. Equalities include all
physical table values and the mark sets at every name rank. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d}

/-- Extensionality of fully marked named endpoint inventories in their physical rows and the two formal vertices. -/
theorem NamedTreeInventory.ext_data {A B : NamedTreeInventory hd n} (g : A.graph=B.graph) (l : A.root=B.root)
    (r : A.tip=B.tip) (t : ∀ i, A.table i=B.table i) (m : ∀ i, (A.marks i).val=(B.marks i).val) : A=B := by
  cases A; cases B
  dsimp only at g l r t m
  subst_vars
  obtain rfl := funext t
  obtain rfl := funext fun i ↦ Subtype.ext (m i)
  rfl

/-- Extensionality of completely marked named forest inventories. -/
theorem NamedForestInventory.ext_data {A B : NamedForestInventory hd n} (g : A.graph=B.graph) (l : A.root=B.root)
    (r : A.tip=B.tip) (t : ∀ i, A.table i=B.table i) (m : ∀ i, (A.marks i).val=(B.marks i).val) : A=B := by
  cases A; cases B
  dsimp only at g l r t m
  subst_vars
  obtain rfl := funext t
  obtain rfl := funext fun i ↦ Subtype.ext (m i)
  rfl

/-- A joined physical bond is an actual free edge separating the formal vertices of the reconstructed tree. -/
def NamedForestInventory.freeCut (F : NamedForestInventory hd n) (q : F.Join) : NamedCut (F.joinedInventory q) := by
  let u := F.joined q
  refine ⟨q.1.val,q.2.1.val,u.adjacent,?_,?_,?_,?_⟩
  · exact u.deletion.symm ▸ u.near_reached
  · exact u.deletion.symm ▸ u.far_reached
  · exact fun h ↦ (F.join_nonadjacent q).2 ((F.neighbour_mem _ _).mp (mem_powerset.mp (F.marks _).property h))
  · exact fun h ↦ (F.join_nonadjacent q).2 (((F.neighbour_mem _ _).mp (mem_powerset.mp (F.marks _).property h)).symm)

/-- Deleting a distinguished free physical edge and rejoining at that same bond restores the whole original marked tree. -/
theorem NamedCut.join_after_cut {T : NamedTreeInventory hd n} (c : NamedCut T) : c.forest.joinedInventory c.candidate=T := by
  let F := c.forest
  let q := c.candidate
  have rows (i : Fin n) (k : ℕ) : k∈(F.joinedTable q i).2.1 ↔ k∈(T.table i).2.1 := by
    rw [F.joinedTable_labels]
    change k∈(c.cutTable i).2.1 ∨ (i=c.near ∧ k=c.far.val) ∨ (i=c.far ∧ k=c.near.val) ↔ _
    rw [c.cut_labels]
    constructor
    · rintro (⟨h,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact h
      · exact (T.labels _ _).mpr (.inl ⟨_,c.adj,rfl⟩)
      · exact (T.labels _ _).mpr (.inl ⟨_,c.adj.symm,rfl⟩)
    · tauto
  apply NamedTreeInventory.ext_data
  · change (T.graph \ edge c.near c.far) ⊔ edge c.near c.far=T.graph
    rw [sdiff_sup_self,sup_eq_left.mpr ((edge_le_iff T.graph).mpr (.inr c.adj))]
  · rfl
  · rfl
  · intro i; apply table_eq_of_rows hd ((F.joinedTable_base q i).trans (c.cut_base i)) (Finset.ext (rows i))
    intro k hk
    rcases (F.joinedTable_labels q i k).mp hk with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (F.joined_port_old q i k old).trans (c.cut_port_old i k old)
    · exact (F.joined_port_new q).1
    · exact (F.joined_port_new q).2.trans (congrArg Prod.swap (T.reciprocal _ _ c.adj))
  · intro i; rfl

/-- Cutting the distinguished new edge at any of the possible physical joins restores the whole original two-component forest and all its marks. -/
theorem NamedForestInventory.cut_after_join (F : NamedForestInventory hd n) (q : F.Join) : (F.freeCut q).forest=F := by
  let c := F.freeCut q
  have ne := (F.join_nonadjacent q).1
  have freshL := mt (F.neighbour_mem q.1.val q.2.1.val).mp (F.join_nonadjacent q).2
  have freshR := mt (F.neighbour_mem q.2.1.val q.1.val).mp (fun h ↦ (F.join_nonadjacent q).2 h.symm)
  have rows (i : Fin n) (k : ℕ) : k∈(c.cutTable i).2.1 ↔ k∈(F.table i).2.1 := by
    rw [c.cut_labels]
    change k∈(F.joinedTable q i).2.1 ∧ ¬(i=q.1.val ∧ k=q.2.1.val.val) ∧ ¬(i=q.2.1.val ∧ k=q.1.val.val) ↔ _
    rw [F.joinedTable_labels]
    constructor
    · rintro ⟨h,hn,hf⟩; exact h.resolve_right (not_or.mpr ⟨hn,hf⟩)
    · intro h
      refine ⟨.inl h,?_,?_⟩
      · intro eq; rw [eq.1,eq.2] at h; exact freshL h
      · intro eq; rw [eq.1,eq.2] at h; exact freshR h
  apply NamedForestInventory.ext_data
  · exact (F.joined q).deletion
  · rfl
  · rfl
  · intro i
    apply table_eq_of_rows hd ((c.cut_base i).trans (F.joinedTable_base q i)) (Finset.ext (rows i))
    intro k hk
    exact (c.cut_port_old i k hk).trans (F.joined_port_old q i k ((rows i k).mp hk))
  · intro i; rfl

/-- Transporting a marked cut between equal complete trees needs only its near and far ranks, since the physical row is read from the tree. -/
theorem NamedCut.heq_of_ranks {S T : NamedTreeInventory hd n} (eq : S=T) (a : NamedCut S) (b : NamedCut T)
    (hn : a.near=b.near) (hf : a.far=b.far) : HEq a b := by
  subst T; cases a; cases b; dsimp only at hn hf; subst_vars; rfl

/-- A physical reconnection across equal forests is determined by its two distinct ranks and its ordered lattice bond. -/
theorem NamedForestInventory.join_heq {F G : NamedForestInventory hd n} (eq : F=G) (a : F.Join) (b : G.Join)
    (hn : a.1.val=b.1.val) (hf : a.2.1.val=b.2.1.val) (hb : a.2.2.val=b.2.2.val) : HEq a b := by
  subst G
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨xy,hxy⟩⟩ := a
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩,⟨uv,huv⟩⟩ := b
  dsimp only at hn hf hb; subst_vars; rfl

/-- Bijection of the complete finite named and marked inventories with a distinguished free path edge, and the complete residual two-component inventories with a chosen physical boundary bond. It retains the formal slots, every physical row and all incidence marks. -/
def markedCutRejoin (hd : 2≤d) (n : ℕ) :
    ((T : NamedTreeInventory hd n) × NamedCut T) ≃ ((F : NamedForestInventory hd n) × F.Join) where
  toFun t := ⟨t.2.forest,t.2.candidate⟩
  invFun f := ⟨f.1.joinedInventory f.2,f.1.freeCut f.2⟩
  left_inv := by
    rintro ⟨T,c⟩
    exact Sigma.ext c.join_after_cut (NamedCut.heq_of_ranks c.join_after_cut _ c rfl rfl)
  right_inv := by
    rintro ⟨F,q⟩
    exact Sigma.ext (F.cut_after_join q) (NamedForestInventory.join_heq (F.cut_after_join q) _ q rfl rfl (F.joined_port_new q).1)

end BRW.Simplified.Dimer
