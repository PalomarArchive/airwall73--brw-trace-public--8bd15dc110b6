module

public import BRW.SimplifiedDimerRankedJoin
public import Mathlib.Data.List.Chain

@[expose] public section

/-! Root each of the two residual components at its own formal
incidence, using paths in the actual surviving forest. -/

noncomputable section
open LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer.NamedForestInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (F : NamedForestInventory hd n)

/-- The root of an ordinary component, selected by its own formal incidence. -/
def pieceRoot (far : Bool) := if far then F.tip else F.root

/-- The ordinary entrance label on the selected component. -/
def formalLabel (n : ℕ) (far : Bool) := if far then n+1 else n

/-- All original ranks on one connected component after deletion. -/
abbrev Part (far : Bool) := {i : Fin n // F.graph.Reachable (F.pieceRoot far) i}

/-- The simple route from the chosen formal entrance to a given rank. -/
def piecePath (far : Bool) (i : F.Part far) : F.graph.Walk (F.pieceRoot far) i.val := i.property.exists_isPath.choose

/-- Every route just chosen is the unique simple route in the residual forest. -/
theorem piecePath_unique (far : Bool) (i : F.Part far) : (F.piecePath far i).IsPath ∧
    ∀ w : F.graph.Walk (F.pieceRoot far) i.val, w.IsPath → w=F.piecePath far i :=
  ⟨i.property.exists_isPath.choose_spec,fun w path ↦ congrArg Subtype.val
    ((F.acyclic.subsingleton_path _ _).elim ⟨w,path⟩ ⟨_,i.property.exists_isPath.choose_spec⟩)⟩

/-- Read the incoming neighbour rank after orienting the far piece anew. -/
def pieceEntrance (far : Bool) (i : F.Part far) : ℕ :=
  if i.val=F.pieceRoot far then formalLabel n far else (F.piecePath far i).penultimate.val

/-- The selected component contains its own formal row and cannot contain the other one. -/
theorem piece_formal (far : Bool) (i : F.Part far) (l : ℕ) :
    (i.val=F.root ∧ l=n) ∨ (i.val=F.tip ∧ l=n+1) ↔ i.val=F.pieceRoot far ∧ l=formalLabel n far := by
  have h := i.property
  cases far with
  | false =>
    change F.graph.Reachable F.root i.val at h
    have ne : i.val≠F.tip := fun e ↦ F.separate (e ▸ h)
    simp [pieceRoot,formalLabel,ne]
  | true =>
    change F.graph.Reachable F.tip i.val at h
    have ne : i.val≠F.root := fun e ↦ F.separate ((e ▸ h).symm)
    simp [pieceRoot,formalLabel,ne]

/-- The reoriented incoming incidence is present in the original physical table. -/
theorem pieceEntrance_mem (far : Bool) (i : F.Part far) : F.pieceEntrance far i∈(F.table i.val).2.1 := by
  rw [F.labels,pieceEntrance]
  split
  next h => exact .inr ((F.piece_formal far i _).mpr ⟨h,rfl⟩)
  next h => exact .inl ⟨_,((F.piecePath far i).adj_penultimate (Walk.not_nil_of_ne (Ne.symm h))).symm,rfl⟩

/-- Real children in the original rank coordinates of one ordinary component. -/
abbrev PieceChildren (far : Bool) (i : F.Part far) :=
  {j : F.Part far // F.graph.Adj i.val j.val ∧ j.val.val≠F.pieceEntrance far i}

/-- Extending a piece path by an outgoing surviving edge gives its child's
unique path and that child's incoming rank. -/
theorem piece_child_path {far : Bool} {i : F.Part far} (k : F.PieceChildren far i) :
    F.piecePath far k.val=(F.piecePath far i).concat k.property.1 ∧ F.pieceEntrance far k.val=i.val.val := by
  have ni : k.val.val∉(F.piecePath far i).support := by
    intro mem
    by_cases hr : i.val=F.pieceRoot far
    · have nil : (F.piecePath far i).support=[i.val] := by
        rcases i with ⟨i,hi⟩; dsimp only at hr; subst i
        rw [←(F.piecePath_unique far _).2 Walk.nil Walk.IsPath.nil]; rfl
      exact k.property.1.ne (by simpa [nil] using mem : k.val.val=i.val).symm
    · have inc : F.pieceEntrance far i=(F.piecePath far i).penultimate.val := ite_eq_right hr
      exact k.property.2 ((congrArg Fin.val (F.acyclic.eq_penultimate_of_adj_end (F.piecePath_unique far i).1 k.property.1 mem)).trans inc.symm)
  have h := ((F.piecePath_unique far k.val).2 _ ((F.piecePath_unique far i).1.concat ni k.property.1)).symm
  have nr : k.val.val≠F.pieceRoot far := fun e ↦ ni (e.symm ▸ (F.piecePath far i).start_mem_support)
  exact ⟨h,by simp only [pieceEntrance,ite_eq_right nr,h,Walk.penultimate_concat]⟩

/-- Every outgoing table label in a closed ordinary component is one real
child. The common pooled name ranks are retained at repeated physical bonds. -/
def pieceExits (far : Bool) (i : F.Part far) :
    ↥((F.table i.val).2.1.erase (F.pieceEntrance far i)) ≃ F.PieceChildren far i := by
  let enc (k : F.PieceChildren far i) : ↥((F.table i.val).2.1.erase (F.pieceEntrance far i)) :=
    ⟨k.val.val.val,mem_erase.mpr ⟨k.property.2,(F.neighbour_mem _ _).mpr k.property.1⟩⟩
  refine (Equiv.ofBijective enc ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Fin.ext (congrArg Subtype.val h))),?_⟩).symm
  rintro ⟨l,hl⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp hl
  rcases (F.labels _ _).mp mem with ⟨j,edge,rfl⟩ | formal
  · exact ⟨⟨⟨j,i.property.trans edge.reachable⟩,edge,ne⟩,rfl⟩
  · have h := (F.piece_formal far i l).mp formal
    exact (ne (by rw [pieceEntrance,ite_eq_left h.1]; exact h.2)).elim

/-- Reading the outgoing equivalence gives exactly the original numeric rank. -/
theorem pieceExits_rank (far : Bool) (i : F.Part far) (l : ↥((F.table i.val).2.1.erase (F.pieceEntrance far i))) :
    (F.pieceExits far i l).val.val.val=l.val := congrArg Subtype.val ((F.pieceExits far i).symm_apply_apply l)

/-- True descendant ranks in a rooted residual component. -/
abbrev PieceBelow (far : Bool) (i : F.Part far) := {v : F.Part far // (F.piecePath far i).support <+: (F.piecePath far v).support}

/-- The list of ranks on an outgoing child's route appends precisely its rank. -/
theorem piece_child_support {far : Bool} {i : F.Part far} (k : F.PieceChildren far i) :
    (F.piecePath far k.val).support=(F.piecePath far i).support++[k.val.val] := by rw [(F.piece_child_path k).1,Walk.support_concat]

/-- A strict descendant of a vertex enters by a unique outgoing branch,
as recovered from the actual surviving graph path. -/
theorem piece_first_child {far : Bool} {i u : F.Part far} (pre : (F.piecePath far i).support <+: (F.piecePath far u).support) (ne : u≠i) :
    ∃ k : F.PieceChildren far i, (F.piecePath far k.val).support <+: (F.piecePath far u).support := by
  obtain ⟨tail,he⟩ := pre
  cases tail with
  | nil =>
    rw [List.append_nil] at he
    have last (v : F.Part far) : (F.piecePath far v).support.getLast?=some v.val := by simp [List.getLast?_eq_getLast_of_ne_nil]
    exact (ne (Subtype.ext (Option.some.inj ((last u).symm.trans ((congrArg List.getLast? he.symm).trans (last i)))))).elim
  | cons k rest =>
    have edge : F.graph.Adj i.val k := (List.isChain_append.mp (he.symm ▸ (F.piecePath far u).isChain_adj_support)).2.2
      i.val (by simp [List.getLast?_eq_getLast_of_ne_nil]) k (by simp)
    have absent : k∉(F.piecePath far i).support := fun h ↦
      (List.disjoint_of_nodup_append (he.symm ▸ (F.piecePath_unique far u).1.support_nodup)) h (List.mem_cons_self ..)
    have out : k.val≠F.pieceEntrance far i := by
      unfold pieceEntrance; split
      next => have := k.isLt; cases far <;> simp [formalLabel] <;> omega
      next => intro e; exact absent ((Fin.ext e).symm ▸ (F.piecePath far i).getVert_mem_support _)
    let c : F.PieceChildren far i := ⟨⟨k,i.property.trans edge.reachable⟩,edge,out⟩
    refine ⟨c,?_⟩; rw [F.piece_child_support c]; exact ⟨rest,by simpa [List.append_assoc,c] using he⟩

/-- The descendant set splits into the current owner and the disjoint
sets indexed by all of its true outgoing children. -/
def pieceBelowEquiv (far : Bool) (i : F.Part far) : Option ((k : F.PieceChildren far i) × F.PieceBelow far k.val) ≃ F.PieceBelow far i := by
  let f : Option ((k : F.PieceChildren far i) × F.PieceBelow far k.val) → F.PieceBelow far i
    | none => ⟨i,List.prefix_refl _⟩
    | some ⟨k,u⟩ => ⟨u.val,((F.piece_child_support k).symm ▸ List.prefix_append _ [k.val.val]).trans u.property⟩
  have noRoot (k : F.PieceChildren far i) (u : F.PieceBelow far k.val) : u.val≠i := by
    intro eq; have h := u.property.length_le; rw [eq,F.piece_child_support k,List.length_append,List.length_singleton] at h; omega
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_ | ⟨a,u⟩) (_ | ⟨b,v⟩) hh
    · rfl
    · exact (noRoot b v (congrArg Subtype.val hh).symm).elim
    · exact (noRoot a u (congrArg Subtype.val hh)).elim
    · have eq : u.val=v.val := congrArg Subtype.val hh
      obtain ⟨u,hu⟩ := u; obtain ⟨v,hv⟩ := v; change u=v at eq
      have hp := List.prefix_iff_eq_take.mp hu
      have hq := List.prefix_iff_eq_take.mp hv
      rw [F.piece_child_support a,eq,List.length_append,List.length_singleton] at hp
      rw [F.piece_child_support b,List.length_append,List.length_singleton] at hq
      have ab : a=b := Subtype.ext (Subtype.ext (List.singleton_inj.mp (List.append_cancel_left (hp.trans hq.symm))))
      subst b; subst v; rfl
  · intro u; by_cases eq : u.val=i
    · exact ⟨none,Subtype.ext eq.symm⟩
    · obtain ⟨k,hk⟩ := F.piece_first_child u.property eq
      exact ⟨some ⟨k,⟨u.val,hk⟩⟩,Subtype.ext rfl⟩

end BRW.Simplified.Dimer.NamedForestInventory
