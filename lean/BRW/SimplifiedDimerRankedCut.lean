module

public import BRW.SimplifiedDimerJoinedTree
public import BRW.SimplifiedDimerTableRecovery

@[expose] public section

/-! Delete an actual unmarked edge on the root-to-tip path. All physical
table rows away from the two removed incidences keep their original
neighbour ranks, even when two ports have the same prescribed sites. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d}

/-- A real free edge separating the formal root and tip in an entire named tree. -/
structure NamedCut (T : NamedTreeInventory hd n) where
  near : Fin n
  far : Fin n
  adj : T.graph.Adj near far
  rootNear : (T.graph.deleteEdges {s(near,far)}).Reachable T.root near
  tipFar : (T.graph.deleteEdges {s(near,far)}).Reachable T.tip far
  unmarkedNear : far.val∉(T.marks near).val
  unmarkedFar : near.val∉(T.marks far).val

/-- Omitting a neighbour from a physical table deletes that single labelled incidence. -/
def erasePort (T : Table d) (k : ℕ) : Table d :=
  ⟨T.1,T.2.1.erase k,fun i ↦ T.2.2 ⟨i.val,mem_of_mem_erase i.property⟩⟩

namespace NamedCut
variable {T : NamedTreeInventory hd n} (c : NamedCut T)

/-- Forest genealogy after cutting the selected free edge, still on the original ranked names. -/
abbrev forestGraph := T.graph.deleteEdges {s(c.near,c.far)}

/-- Surviving adjacency is exactly old adjacency away from the removed named pair. -/
theorem survives (i j : Fin n) : c.forestGraph.Adj i j ↔ T.graph.Adj i j ∧
    ¬(i=c.near ∧ j=c.far) ∧ ¬(i=c.far ∧ j=c.near) := by
  simp only [forestGraph,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,not_or]

/-- The cut physical edge is in the dimer boundary, with sites read at its near incidence in their original order. -/
theorem physical_mem : ((tablePort hd (T.table c.near) c.far).inside,(tablePort hd (T.table c.near) c.far).outside)∈
    bonds (T.table c.near).1 (T.table c.far).1 := by
  let P := tablePort hd (T.table c.near) c.far
  let Q := tablePort hd (T.table c.far) c.near
  have eq : (P.inside,P.outside)=(Q.outside,Q.inside) := T.reciprocal _ _ c.adj
  have siteEq : P.outside=Q.inside := congrArg Prod.snd eq
  have farSite : P.outside∈sites (T.table c.far).1 := (congrArg (fun w ↦ w∈sites (T.table c.far).1) siteEq).mpr Q.inside_mem
  have ne : (T.table c.near).1≠(T.table c.far).1 := fun h ↦ P.outside_notMem ((congrArg (fun a ↦ P.outside∈sites a) h).mpr farSite)
  change (P.inside,P.outside)∈bonds _ _
  rw [bonds,ite_eq_right ne]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨P.inside_mem,farSite⟩,P.adjacent⟩

/-- The path-edge deletion, retaining exactly which physical bond the original edge used. -/
def cutEdge : TreeRejoin T.table c.forestGraph T.root T.tip :=
  ⟨T.graph,c.near,c.far,_,T.tree,c.adj,c.physical_mem,rfl,c.rootNear,c.tipFar⟩

/-- The two incident tables lose each other's ranks; all other physical rows are unchanged. -/
def cutTable (i : Fin n) : Table d :=
  if i=c.near then erasePort (T.table i) c.far else if i=c.far then erasePort (T.table i) c.near else T.table i

/-- Exact surviving labels at all vertices of the forest obtained by this deletion. -/
theorem cut_labels (i : Fin n) (l : ℕ) : l∈(c.cutTable i).2.1 ↔ l∈(T.table i).2.1 ∧
    ¬(i=c.near ∧ l=c.far.val) ∧ ¬(i=c.far ∧ l=c.near.val) := by
  by_cases h : i=c.near
  · subst i; rw [show c.cutTable c.near=erasePort (T.table c.near) c.far from ite_eq_left rfl]
    change l∈(T.table c.near).2.1.erase c.far ↔ _; simp [c.adj.ne,and_comm]
  · by_cases k : i=c.far
    · subst i; rw [show c.cutTable c.far=erasePort (T.table c.far) c.near from (ite_eq_right h).trans (ite_eq_left rfl)]
      change l∈(T.table c.far).2.1.erase c.near ↔ _; simp [h,and_comm]
    · rw [show c.cutTable i=T.table i from (ite_eq_right h).trans (ite_eq_right k)]; simp [h,k]

/-- No recorded mark is erased by cutting a free path edge. -/
theorem marks_survive (i : Fin n) : (T.marks i).val⊆(c.cutTable i).2.1 := by
  intro l hl; apply (c.cut_labels i l).mpr
  refine ⟨mem_powerset.mp (T.marks i).property hl,?_,?_⟩
  · intro h; apply c.unmarkedNear; rw [← h.1,← h.2]; exact hl
  · intro h; apply c.unmarkedFar; rw [← h.1,← h.2]; exact hl

/-- The prescribed physical dimer at each colony is identical before and after deleting the edge. -/
theorem cut_base (i : Fin n) : (c.cutTable i).1=(T.table i).1 := by unfold cutTable; split; rfl; split <;> rfl

/-- The sites of any surviving incidence agree in the original endpoint and in its residual forest. -/
theorem cut_port_old (i : Fin n) (k : ℕ) (hk : k∈(c.cutTable i).2.1) :
    ((tablePort hd (c.cutTable i) k).inside,(tablePort hd (c.cutTable i) k).outside)=
      ((tablePort hd (T.table i) k).inside,(tablePort hd (T.table i) k).outside) := by
  obtain ⟨old,l,r⟩ := (c.cut_labels i k).mp hk
  by_cases hn : i=c.near
  · subst i; rw [show c.cutTable c.near=erasePort (T.table c.near) c.far from ite_eq_left rfl]
    simp [tablePort,erasePort,old,show k≠c.far.val from fun e ↦ l ⟨rfl,e⟩]
  · by_cases hf : i=c.far
    · subst i; rw [show c.cutTable c.far=erasePort (T.table c.far) c.near from (ite_eq_right hn).trans (ite_eq_left rfl)]
      simp [tablePort,erasePort,old,show k≠c.near.val from fun e ↦ r ⟨rfl,e⟩]
    · rw [show c.cutTable i=T.table i from (ite_eq_right hn).trans (ite_eq_right hf)]

/-- Deleting any actual distinguished free path edge yields a whole named two-component inventory with the same formal ports and surviving mark sets. -/
def forest : NamedForestInventory hd n where
  graph := c.forestGraph
  acyclic := T.tree.isAcyclic.anti (deleteEdges_le ..)
  root := T.root
  tip := T.tip
  separate := c.cutEdge.separates
  cover := c.cutEdge.cover
  table := c.cutTable
  marks i := ⟨(T.marks i).val,mem_powerset.mpr (c.marks_survive i)⟩
  normalized i := by rw [c.cut_base]; exact T.normalized i
  labels v l := by
    rw [c.cut_labels,T.labels]
    simp_rw [c.survives]
    constructor
    · rintro ⟨(⟨w,h,rfl⟩ | h | h),nr,nf⟩
      · exact .inl ⟨w,⟨h,fun ⟨he,hj⟩ ↦ nr ⟨he,congrArg Fin.val hj⟩,fun ⟨he,hj⟩ ↦ nf ⟨he,congrArg Fin.val hj⟩⟩,rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (⟨w,⟨h,nr,nf⟩,rfl⟩ | ⟨hr,rfl⟩ | ⟨ht,rfl⟩)
      · exact ⟨.inl ⟨w,h,rfl⟩,fun ⟨he,hj⟩ ↦ nr ⟨he,Fin.ext hj⟩,fun ⟨he,hj⟩ ↦ nf ⟨he,Fin.ext hj⟩⟩
      · exact ⟨.inr (.inl ⟨hr,rfl⟩),fun h ↦ c.far.isLt.ne h.2.symm,fun h ↦ c.near.isLt.ne h.2.symm⟩
      · have := c.near.isLt; have := c.far.isLt
        exact ⟨.inr (.inr ⟨ht,rfl⟩),fun h ↦ by have := h.2; omega,fun h ↦ by have := h.2; omega⟩
  reciprocal i j h := by
    have row (v w : Fin n) (adj : c.forestGraph.Adj v w) : w.val∈(c.cutTable v).2.1 := by
      obtain ⟨old,nr,nf⟩ := (c.survives v w).mp adj
      exact (c.cut_labels v w).mpr ⟨(T.labels v w).mpr (.inl ⟨w,old,rfl⟩),fun ⟨he,hw⟩ ↦ nr ⟨he,Fin.ext hw⟩,fun ⟨he,hw⟩ ↦ nf ⟨he,Fin.ext hw⟩⟩
    exact (c.cut_port_old i j (row i j h)).trans ((T.reciprocal i j ((c.survives i j).mp h).1).trans
      (congrArg Prod.swap (c.cut_port_old j i (row j i h.symm))).symm)

/-- Membership in the finite rooted component is precisely reachability from its root. -/
theorem mem_cutIndices (G : SimpleGraph (Fin n)) (a b : Fin n) : b∈cutIndices G a ↔ G.Reachable a b := by simp [cutIndices]

/-- The original deleted physical bond is one of the candidates across the recovered forest partition. -/
def candidate : c.forest.Join := by
  let A := cutIndices c.forestGraph T.root
  have hl : c.near∈A := (mem_cutIndices _ _ _).mpr c.rootNear
  have hr : c.far∉A := fun h ↦ c.cutEdge.separates (((mem_cutIndices _ _ _).mp h).trans c.tipFar.symm)
  refine ⟨⟨c.near,hl⟩,⟨c.far,mem_sdiff.mpr ⟨mem_univ _,hr⟩⟩,⟨((tablePort hd (T.table c.near) c.far).inside,(tablePort hd (T.table c.near) c.far).outside),?_⟩⟩
  change _∈bonds (c.cutTable c.near).1 (c.cutTable c.far).1
  rw [c.cut_base,c.cut_base]; exact c.physical_mem

end NamedCut
end BRW.Simplified.Dimer
