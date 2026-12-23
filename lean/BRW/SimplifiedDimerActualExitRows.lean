module

public import BRW.SimplifiedDimerAddressMarks
public import BRW.SimplifiedDimerWindowPorts

@[expose] public section

/-! Identify every outward row of a ranked colony with its actual
parent-to-child particle edge in the original filled ordinary genealogy.
Rooted subtrees are transported at their true first-exit addresses. -/

noncomputable section
open LatticeProb Finset Set
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- A real particle has the root as its owner exactly inside the
ordinary stopped interior. -/
theorem root_owner_iff {a x : Site d} (hb : base a=a) (hx : x∈sites a) (X : Ord.Sample d) (w : List ℕ)
    (hw : w∈ordinaryTree X.1) : owner x X.2 w=[] ↔ w∈interior a x X := by
  refine ⟨fun h ↦ ?_,owner_interior hb X w⟩
  rcases first_exit_covers hx X w hw with inside | ⟨v,hv,⟨l,rfl⟩⟩
  · exact inside
  · have pre := owner_below_entry x X.2 (owner_exit hb X v hv) l
    rw [h] at pre; exact (hv.1 (List.prefix_nil.mp pre)).elim

/-- A living child slot leaving a particular colony, oriented from its
actual parent particle to its actual child. -/
def outgoingSlot (x : Site d) (X : Ord.Sample d) (r w : List ℕ) (k : ℕ) : Prop :=
  w++[k]∈ordinaryTree X.1 ∧ owner x X.2 w=r ∧ base (position x X.2 w)≠base (position x X.2 (w++[k]))

/-- At the root the actual external slots are exactly the first exits
in the stopped configuration. -/
theorem root_outgoing_iff {a x : Site d} (hb : base a=a) (hx : x∈sites a) (X : Ord.Sample d) (w : List ℕ) (k : ℕ) :
    outgoingSlot x X [] w k ↔ w++[k]∈exits a x X := by
  rw [child_exit]
  have cell (y : Site d) : y∈sites a ↔ base y=a := by
    have he := (base_eq_iff y a); rw [hb] at he; exact he.symm
  constructor
  · rintro ⟨child,h,step⟩
    obtain ⟨parent,ok⟩ := (child_mem_ordinaryTree ..).mp child
    have inside := (root_owner_iff hb hx X w parent).mp h
    have same := (cell _).mp (inside.2 _ (List.prefix_refl _))
    exact ⟨inside,ok,fun h ↦ step (same.trans ((cell _).mp h).symm)⟩
  · rintro ⟨inside,ok,away⟩
    have same := (cell _).mp (inside.2 _ (List.prefix_refl _))
    exact ⟨(child_mem_ordinaryTree ..).mpr ⟨inside.1,ok⟩,owner_interior hb X w inside,
      fun h ↦ away ((cell _).mpr (h.symm.trans same))⟩

/-- Under a true first-exit prefix the outgoing slot predicate agrees
with the one in that original child subtree. -/
theorem branch_outgoing_iff {a : Site d} (hb : base a=a) (P : ℕ → Port a) (I : Finset ℕ) (j : ℕ)
    (g : ↥(I.erase j) → List ℕ) (X : Ord.Sample d) (fit : Fits P I j g X) (i : ↥(I.erase j)) (r w : List ℕ) (k : ℕ) :
    outgoingSlot (P j).inside X (g i++r) (g i++w) k ↔ outgoingSlot (P i).outside (branchTrees g X i) r w k := by
  have ex : g i∈exits a (P j).inside X := fit.2.1 ▸ Set.mem_range_self i
  unfold outgoingSlot
  rw [List.append_assoc,←branchTrees_particle g X i ex.2.1,branchTrees_owner hb P I j g X fit i,
    ←branchTrees_position P I j g X fit i w,←branchTrees_position P I j g X fit i (w++[k])]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨List.append_cancel_left,congrArg (g i++·)⟩

/-- Child word corresponding to each non-entrance row, in the original
address space of a complete realized chart. -/
def BranchShape.exitWord (hd : 2≤d) : (S : BranchShape d) → S.Assignment hd →
    (u : S.Nodes) → ↥((S.tableAt u).2.1.erase (S.incomingRow u)) → List ℕ
  | .vacant,_,u => nomatch u
  | .colony _ _ _ _,a,none => a.1.val.1
  | .colony _ _ _ ch,a,some ⟨i,u⟩ => fun b ↦ a.1.val.1 i++(ch i).exitWord hd (a.2 i) u b

/-- A first exit is a genuine child word, at every depth of the chart. -/
theorem BranchShape.exitWord_ne_nil (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (u : S.Nodes)
    (b : ↥((S.tableAt u).2.1.erase (S.incomingRow u))) : S.exitWord hd a u b≠[] := by
  induction S with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    cases u with
    | none =>
      obtain ⟨X,_,_,hf⟩ := a.1.property
      exact (show a.1.val.1 b∈exits T.1 _ X from hf.2.1 ▸ Set.mem_range_self b).1
    | some z => exact fun h ↦ ih z.1 (a.2 z.1) z.2 b (List.append_eq_nil_iff.mp h).2

/-- Each outgoing table row has its correct directed bond in the original
ordinary genealogy. The equivalence tests the specified *particle* slot,
so different exits across the same physical sites remain distinct. -/
theorem BranchShape.outgoing_rows (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd)
    (hn : S.normalized) (hc : S.compatible hd) (x : Site d) (start : S.startsAt hd x) (X : Ord.Sample d) (real : X∈S.realEvent hd a)
    (u : S.Nodes) (w : List ℕ) (k : ℕ) :
    outgoingSlot x X (S.nodeKey hd a u) w k ↔ ∃ i, S.exitWord hd a u i=w++[k] ∧
      position x X.2 w=(tablePort hd (S.tableAt u) i.val).inside ∧ position x X.2 (w++[k])=(tablePort hd (S.tableAt u) i.val).outside := by
  induction S generalizing x X w with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    let P := tablePort hd T
    let g := a.1.val.1
    have he : x=(P j).inside := start
    subst x
    have fit := (realized_cylinder a.1.property real.1).2
    cases u with
    | none =>
      change outgoingSlot (P j).inside X [] w k ↔ ∃ i : ↥(T.2.1.erase j.val), g i=w++[k] ∧ _ ∧ _
      rw [root_outgoing_iff hn.1 (P j).inside_mem,←fit.2.1]
      constructor
      · rintro ⟨i,eq⟩
        change g i=w++[k] at eq
        have h := fit.2.2 i
        change position (P j).inside X.2 (g i).dropLast=(P i).inside ∧ position (P j).inside X.2 (g i)=(P i).outside at h
        rw [eq,List.dropLast_concat] at h; exact ⟨i,eq,h.1,h.2⟩
      · rintro ⟨i,h,_,_⟩; exact ⟨i,h⟩
    | some q =>
      obtain ⟨i,v⟩ := q
      have child (y : List ℕ) := ih i (a.2 i) (hn.2 i) (hc i).2 (P i).outside
        ((ch i).startsAt_exit hd (P i) (hc i).1) (branchTrees g X i) (real.2 i) v y
      change outgoingSlot (P j).inside X (g i++(ch i).nodeKey hd (a.2 i) v) w k ↔ ∃ b, g i++(ch i).exitWord hd (a.2 i) v b=w++[k] ∧ _ ∧ _
      constructor
      · intro h
        have pre : g i <+: w := (List.prefix_append ..).trans (h.2.1 ▸ owner_prefix (P j).inside X.2 w)
        obtain ⟨y,rfl⟩ := pre
        obtain ⟨b,eq,hx,hy⟩ := (child y).mp ((branch_outgoing_iff hn.1 P _ _ g X fit i _ y k).mp h)
        exact ⟨b,by rw [eq,List.append_assoc],(branchTrees_position P _ _ g X fit i y).symm.trans hx,
          by rw [List.append_assoc]; exact (branchTrees_position P _ _ g X fit i (y++[k])).symm.trans hy⟩
      · rintro ⟨b,eq,hx,hy⟩
        have nonempty := (ch i).exitWord_ne_nil hd (a.2 i) v b
        have p := congrArg List.dropLast eq
        rw [List.dropLast_append_of_ne_nil nonempty,List.dropLast_concat] at p
        subst w
        apply (branch_outgoing_iff hn.1 P _ _ g X fit i _ _ k).mpr
        apply (child _).mpr
        exact ⟨b,List.append_cancel_left (eq.trans (List.append_assoc ..)),(branchTrees_position P _ _ g X fit i _).trans hx,
          (branchTrees_position P _ _ g X fit i _).trans (by rw [←List.append_assoc]; exact hy)⟩

end BRW.Simplified.Dimer
