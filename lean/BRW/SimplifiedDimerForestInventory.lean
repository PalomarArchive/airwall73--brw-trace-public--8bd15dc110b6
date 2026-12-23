module

public import BRW.SimplifiedDimerForestTopology
public import BRW.SimplifiedDimerForestAssembly

@[expose] public section

/-! Read, reconstruct and distinguish the ranked physical inventories of
both original ordinary trees, retaining their two formal entrances. -/

noncomputable section
open LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {n d : ℕ} [NeZero d] {hd : 2≤d} {x y : Site d}

namespace RankedForestChart
variable (C : RankedForestChart hd x y)

/-- Each pooled ordinary mark belongs to its actual table, whose base and
incoming port are valid at that real rank. -/
theorem rows_valid (i : Fin C.count) : base (C.table i).1=(C.table i).1 ∧ C.marks i⊆(C.table i).2.1 ∧ C.parent i∈(C.table i).2.1 := by
  obtain ⟨s,u,rfl⟩ := C.rank_surjective i
  have v := C.rank_values s u
  rw [v.2.1,v.2.2.1,v.2.2.2.1]
  exact (C.piece s).node_table_valid (C.piece_data s).2.1 u

/-- Real rows are exactly graph neighbours. The two extra labels occur at
their own distinct roots. -/
theorem row_labels (i : Fin C.count) (k : ℕ) :
    k∈(C.table i).2.1 ↔ (∃ j : Fin C.count, C.graph.Adj i j ∧ j.val=k) ∨ (i=C.head false ∧ k=C.count) ∨ (i=C.head true ∧ k=C.count+1) := by
  constructor
  · intro h
    by_cases inc : k=C.parent i
    · rcases C.source_or_parent i with root|⟨j,out⟩
      · cases side : C.far i <;> rw [side] at root
        · exact .inr (.inl ⟨root,inc.trans ((congrArg C.parent root).trans (C.head_values false).2.2.1)⟩)
        · exact .inr (.inr ⟨root,inc.trans ((congrArg C.parent root).trans (C.head_values true).2.2.1)⟩)
      · exact .inl ⟨j,(C.adj_iff ..).mpr (.inr out),(inc.trans (C.out_info out).2.1).symm⟩
    · obtain ⟨j,rank,_⟩ := C.outbound i k (mem_erase.mpr ⟨inc,h⟩)
      exact .inl ⟨j,(C.adj_iff ..).mpr (.inl (by unfold out; rw [rank]; exact mem_erase.mpr ⟨inc,h⟩)),rank⟩
  · rintro (⟨j,adj,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rcases (C.adj_iff ..).mp adj with out|out
      · exact (mem_erase.mp out).2
      · exact (C.out_info out).2.1 ▸ (C.rows_valid i).2.2
    · have e : C.parent (C.head false)=C.count := (C.head_values false).2.2.1
      exact e ▸ (C.rows_valid (C.head false)).2.2
    · have e : C.parent (C.head true)=C.count+1 := (C.head_values true).2.2.1
      exact e ▸ (C.rows_valid (C.head true)).2.2

/-- Every ranked chart of the two independent ordinary samples determines
a complete residual marked physical inventory in its original name order. -/
def inventory : NamedForestInventory hd C.count where
  graph := C.graph
  acyclic := C.graph_acyclic
  root := C.head false
  tip := C.head true
  separate r := Bool.false_ne_true (((C.head_values false).1.symm.trans (C.reach_side r)).trans (C.head_values true).1)
  cover i := by
    have h := C.head_reaches i
    cases e : C.far i <;> rw [e] at h
    · exact .inl h
    · exact .inr h
  table := C.table
  marks i := ⟨C.marks i,mem_powerset.mpr (C.rows_valid i).2.1⟩
  normalized := fun i ↦ (C.rows_valid i).1
  labels := C.row_labels
  reciprocal i j adj := by
    rcases (C.adj_iff ..).mp adj with h|h
    · exact (C.out_info h).2.2.2
    · exact (congrArg Prod.swap (C.out_info h).2.2.2).symm

/-- Complete common physical data, including the separate ranks of the
two roots even when both ordinary trees are singletons. -/
def physicalRows := (⟨C.count,C.head false,C.head true,C.table,C.marks⟩ :
  (m : ℕ) × Fin m × Fin m × (Fin m → Table d) × (Fin m → Finset ℕ))

/-- At the original sites the extracted residual forest has both physical
formal placements prescribed by the finite pairing. -/
theorem actual_placement {z : Site d} (D : RankedForestChart hd 0 z) :
    formalPlacement hd z D.inventory.root D.inventory.tip D.inventory.table := by
  have eq : (formalRootPort hd).outside=(0 : Site d)+dirVec (formalExitDir hd) := by simp [formalRootPort,formalExitDir,dirVec_eq_unit]
  exact ⟨(D.head_values false).2.2.2.trans (Prod.ext rfl eq.symm),(D.head_values true).2.2.2⟩

/-- The two root ranks and all physical rows determine both intrinsic
shapes and the pooled name order. -/
theorem physicalRows_injective : Function.Injective (physicalRows (hd := hd) (x := x) (y := y)) := by
  intro C D same
  obtain ⟨S,T,n,e,cs,ct,ns,nt,bs,bt,es,et,ls,lt⟩ := C
  obtain ⟨U,V,m,o,cu,cv,nu,nv,bu,bv,eu,ev,lu,lv⟩ := D
  have count := congrArg Sigma.fst same
  change n=m at count; subst m
  let C : RankedForestChart hd x y := ⟨S,T,n,e,cs,ct,ns,nt,bs,bt,es,et,ls,lt⟩
  let D : RankedForestChart hd x y := ⟨U,V,n,o,cu,cv,nu,nv,bu,bv,eu,ev,lu,lv⟩
  have pairs : (C.head false,C.head true,C.table,C.marks)=(D.head false,D.head true,D.table,D.marks) := eq_of_heq (Sigma.mk.inj_iff.mp same).2
  simp only [Prod.mk.injEq] at pairs
  obtain ⟨rh,th,tab,mark⟩ := pairs
  have first (s : Bool) (heads : C.head s=D.head s) :
      (C.piece s).firstRank (fun v ↦ (C.rank s v).val) (n+1)=(D.piece s).firstRank (fun v ↦ (D.rank s v).val) (n+1) :=
    (C.piece_head s).choose_spec.1.trans ((congrArg Fin.val heads).trans (D.piece_head s).choose_spec.1.symm)
  have equal (s : Bool) (heads : C.head s=D.head s) : C.piece s=D.piece s :=
    (C.piece s).eq_of_ranked_rows (D.piece s) (C.rank s) (D.rank s) C.table C.marks _ (C.piece_data s).1 (D.piece_data s).1 (first s heads)
      (fun u ↦ ⟨(C.rank_values s u).2.1.symm,(C.rank_values s u).2.2.1.symm⟩)
      (fun u ↦ ⟨(D.rank_values s u).2.1.symm.trans (congrFun tab _).symm,(D.rank_values s u).2.2.1.symm.trans (congrFun mark _).symm⟩)
  have eqL : S=U := equal false rh
  have eqR : T=V := equal true th
  have hL := first false rh
  have hR := first true th
  change S.firstRank (fun u ↦ (e.symm (.inl u)).val) _=U.firstRank (fun u ↦ (o.symm (.inl u)).val) _ at hL
  change T.firstRank (fun u ↦ (e.symm (.inr u)).val) _=V.firstRank (fun u ↦ (o.symm (.inr u)).val) _ at hR
  clear equal first rh th tab mark same C D
  subst U; subst V
  have eqO : e=o := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    rintro (v|v)
    · exact Fin.ext (congrFun (S.ranks_from_first _ _ _ _ _ ls lu hL) v)
    · exact Fin.ext (congrFun (T.ranks_from_first _ _ _ _ _ lt lv hR) v)
  subst o; rfl

end RankedForestChart
end BRW.Simplified.Dimer
