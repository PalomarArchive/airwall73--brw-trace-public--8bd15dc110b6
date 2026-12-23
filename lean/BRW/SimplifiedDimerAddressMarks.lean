module

public import BRW.SimplifiedDimerChartPairing
public import BRW.SimplifiedDimerMarkRelabel

@[expose] public section

/-! The two incidence labellings of a realized stopped tree. At a node
of a native endpoint chart, use its entering address and its actual
first-exit words to convert every neighbour rank into an ordered pair
of particle addresses. The root and the hidden vacancy have distinct keys. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Address key of the entrance, including the separate formal root. -/
def incomingAddress (r : List ℕ) : PortKey := if r=[] then none else some (r,r.dropLast)

/-- Address key of an outgoing incidence at the child of an actual
particle, whether or not it is the terminal vacancy. -/
def outgoingAddress (w : List ℕ) : PortKey := some (w.dropLast,w)

/-- No incoming address represents an outgoing edge. -/
theorem incoming_ne_outgoing (r w : List ℕ) (hw : w≠[]) : incomingAddress r≠outgoingAddress w := by
  unfold incomingAddress outgoingAddress
  split
  · exact nofun
  · intro eq
    obtain ⟨h,k⟩ := Prod.mk.inj (Option.some.inj eq)
    have a := congrArg List.length h
    have b := congrArg List.length k
    have pos := List.length_pos_iff.mpr hw
    simp only [List.length_dropLast] at a b; omega

/-- The concrete, oriented port at a specified rank of a stopped colony
with actual exit assignment g and absolute entrance address r. -/
def stoppedAddress {I : Finset ℕ} (j : I) (g : ↥(I.erase j.val) → List ℕ) (r : List ℕ) (k : I) : PortKey :=
  if h : k.val=j.val then incomingAddress r else outgoingAddress (r++g ⟨k.val,mem_erase.mpr ⟨h,k.property⟩⟩)

/-- Distinct rows of a stopped configuration have distinct concrete
port keys, also at repeated physical bonds. -/
theorem stoppedAddress_injective {I : Finset ℕ} (j : I) (g : ↥(I.erase j.val) → List ℕ)
    (inj : Function.Injective g) (nonempty : ∀ i, g i≠[]) (r : List ℕ) : Function.Injective (stoppedAddress j g r) := by
  intro i k eq
  by_cases a : i.val=j.val <;> by_cases b : k.val=j.val
  · exact Subtype.ext (a.trans b.symm)
  · simp only [stoppedAddress,dite_eq_left a,dite_eq_right b] at eq
    exact (incoming_ne_outgoing _ _ (fun h ↦ nonempty _ (List.append_eq_nil_iff.mp h).2) eq).elim
  · simp only [stoppedAddress,dite_eq_right a,dite_eq_left b] at eq
    exact (incoming_ne_outgoing _ _ (fun h ↦ nonempty _ (List.append_eq_nil_iff.mp h).2) eq.symm).elim
  · simp only [stoppedAddress,dite_eq_right a,dite_eq_right b,outgoingAddress,Option.some.injEq,Prod.mk.injEq] at eq
    exact Subtype.ext (congrArg (fun u : ↥(I.erase j.val) ↦ u.val) (inj (List.append_cancel_left eq.2)))

/-- Absolute keys for every incidence of every colony in the full
realized tree. Recursive descent accumulates the true prefix address. -/
def BranchShape.incidenceAddress (hd : 2≤d) : (S : BranchShape d) → S.Assignment hd → List ℕ →
    (u : S.Nodes) → ↥(S.tableAt u).2.1 → PortKey
  | .vacant,_,_,u => nomatch u
  | .colony _ j _ _,a,r,none => stoppedAddress j a.1.val.1 r
  | .colony _ _ _ ch,a,r,some ⟨i,u⟩ => (ch i).incidenceAddress hd (a.2 i) (r++a.1.val.1 i) u

/-- All finite ranked node tables embed in the original particle-port
address space using the actual interiors of the two adjacent colonies. -/
theorem BranchShape.incidenceAddress_injective (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (r : List ℕ) (u : S.Nodes) :
    Function.Injective (S.incidenceAddress hd a r u) := by
  induction S generalizing r with
  | vacant => exact Empty.elim u
  | colony T j J ch ih =>
    cases u with
    | none =>
      obtain ⟨X,_,_,fit⟩ := a.1.property
      apply stoppedAddress_injective j _ fit.1
      intro i; exact (show a.1.val.1 i∈exits T.1 ((tablePort hd T) j).inside X from fit.2.1 ▸ Set.mem_range_self i).1
    | some u => exact ih u.1 (a.2 u.1) _ u.2

/-- The finite table is in bijection with the distinct addresses of its actual incidences. -/
def portRankEquiv {I : Finset ℕ} (k : I → ℕ) (inj : Function.Injective k) : ↥I ≃ ↥(Finset.univ.image k) :=
  Equiv.ofBijective (fun i ↦ ⟨k i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ inj (congrArg Subtype.val h),fun j ↦ by
      obtain ⟨i,_,hi⟩ := mem_image.mp j.property; exact ⟨i,Subtype.ext hi⟩⟩

/-- Extend the assignment of concrete numeric keys to a permutation of all labels. -/
def portPermutation {I : Finset ℕ} (k : I → ℕ) (inj : Function.Injective k) : Equiv.Perm ℕ :=
  (portRankEquiv k inj).extendSubtype

/-- On the table the extending permutation is the concrete address
assignment itself. -/
theorem portPermutation_apply {I : Finset ℕ} (k : I → ℕ) (inj : Function.Injective k) (i : I) :
    portPermutation k inj i=k i := by
  exact (portRankEquiv k inj).extendSubtype_apply_of_mem i.val i.property

/-- The address permutation obtained from the complete native assignment
at this particular node. -/
def BranchShape.addressPermutation (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (r : List ℕ) (u : S.Nodes) : Equiv.Perm ℕ :=
  portPermutation (Encodable.encode ∘ S.incidenceAddress hd a r u) (Encodable.encode_injective.comp (S.incidenceAddress_injective hd a r u))

/-- Rename a finite physical table without changing either site of any
incidence. -/
def renameTable (T : Table d) (e : Equiv.Perm ℕ) : Table d :=
  ⟨T.1,T.2.1.map e.toEmbedding,fun i ↦ T.2.2 ⟨e.symm i,by
    obtain ⟨k,h,eq⟩ := mem_map.mp i.property
    exact (show e.symm i=k by rw [←eq]; exact e.symm_apply_apply _).symm ▸ h⟩⟩

/-- Renaming one actual table transports its entire mark distribution,
including all possible subsets. -/
theorem renameTable_mark_law (p : CriticalOffspring) (hd : 2≤d) (T : Table d) (e : Equiv.Perm ℕ) :
    (tableMarkMeasure p hd T).map e.finsetCongr=tableMarkMeasure p hd (renameTable T e) := by
  obtain ⟨b,I,P⟩ := T
  apply tableMarkMeasure_relabel
  intro i; apply congrArg P; exact Subtype.ext (e.symm_apply_apply _)

/-- In one draw of the entire conditional mark field, relabelling all
marks of the actual ranked shape to physical address keys has exactly
the law of reading all the address-labelled tables at their true owners.
No independence of the names and their sorted *ranks* is required. -/
theorem BranchShape.addressed_mark_law (p : CriticalOffspring) (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    let r := S.nodeKey hd a
    let e := S.addressPermutation hd a []
    (seedLaw p hd).map (fun U i ↦ (e i).finsetCongr (U (r i,S.tableAt i)))=
      (seedLaw p hd).map (fun U i ↦ U (r i,renameTable (S.tableAt i) (e i))) := by
  let r := S.nodeKey hd a
  let e := S.addressPermutation hd a []
  let seed (T : S.Nodes → Table d) (U : (List ℕ × Table d) → Finset ℕ) (i : S.Nodes) := U (r i,T i)
  have ms (T) : Measurable (seed T) := Measurable.of_eval fun i ↦ measurable_pi_apply (r i,T i)
  have read (T) : (seedLaw p hd).map (seed T)=Measure.infinitePi (fun i ↦ tableMarkMeasure p hd (T i)) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun q : List ℕ × Table d ↦ tableMarkMeasure p hd q.2)
      (f := fun i ↦ (r i,T i)) (fun _ _ h ↦ S.nodeKey_injective hd a (congrArg Prod.fst h))
  let rename (v : S.Nodes → Finset ℕ) (i : S.Nodes) := (e i).finsetCongr (v i)
  change (seedLaw p hd).map (rename ∘ seed S.tableAt)=(seedLaw p hd).map (seed _)
  rw [←Measure.map_map (Measurable.of_eval (fun i ↦ (measurable_of_countable (e i).finsetCongr).comp (measurable_pi_apply i)) : Measurable rename) (ms _),read,read]
  rw [Measure.infinitePi_map_pi _ (fun i ↦ measurable_of_countable (e i).finsetCongr)]
  simp_rw [renameTable_mark_law]; rfl

end BRW.Simplified.Dimer
