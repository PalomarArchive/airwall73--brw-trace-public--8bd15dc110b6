module

public import BRW.SimplifiedDimerTableRecovery

@[expose] public section

/-! Uniqueness of an entire labelled genealogy reconstructed from the
original endpoint or ordinary tree. Vacant addresses, the marking field
and the incoming bond are all held fixed. -/

noncomputable section
open MeasureTheory LatticeProb Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- Entrance test on either kind of branch, allowing an unread child at the vacant slot. -/
def BranchShape.allowsEntrance (hd : 2≤d) (x y : Site d) : BranchShape d → Prop
  | .vacant => True
  | .colony T j _ _ => (tablePort hd T j).inside=x ∧ (tablePort hd T j).outside=y

/-- The child compatibility rule supplies its full incoming physical edge. -/
theorem BranchShape.allows_of_accepts (hd : 2≤d) {b : Site d} (P : Port b) (S : BranchShape d) (h : S.accepts P hd) :
    S.allowsEntrance hd P.outside P.inside := by cases S <;> exact h

/-- Only a vacant branch can have a gap at its root. -/
theorem BranchShape.root_vacant_iff (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) :
    []∈Set.range (S.gapKey hd a) ↔ S=.vacant := by
  cases S with
  | vacant => exact ⟨fun _ ↦ rfl,fun _ ↦ ⟨(),rfl⟩⟩
  | colony T j J ch =>
    obtain ⟨X,_,_,fit⟩ := a.1.property
    constructor
    · rintro ⟨⟨i,v⟩,hk⟩
      exact ((show a.1.val.1 i∈exits T.1 (tablePort hd T j).inside X from fit.2.1 ▸ Set.mem_range_self i).1 (List.append_eq_nil_iff.mp hk).1).elim
    · intro h; cases h

/-- Recover the complete labelled marked tree from one original sample. This uniqueness allows comparison of different prescribed shapes, including configurations on repeated physical bonds. -/
theorem labelled_shape_unique (hd : 2≤d) (S U : BranchShape d) (a : S.Assignment hd) (b : U.Assignment hd)
    (X : Ord.Sample d) (x y : Site d) (f : List ℕ → ℕ) (inj : Function.Injective f) (j₀ : ℕ) (M : List ℕ → Table d → Finset ℕ)
    (hs : S.allowsEntrance hd x y) (ht : U.allowsEntrance hd x y) (ns : S.normalized) (nt : U.normalized)
    (cs : S.compatible hd) (ct : U.compatible hd) (xs : X∈S.realEvent hd a) (xt : X∈U.realEvent hd b)
    (ls : S.labelled hd a f j₀) (lt : U.labelled hd b f j₀)
    (ms : ∀ i, S.marksAt i=M (S.nodeKey hd a i) (S.tableAt i)) (mt : ∀ i, U.marksAt i=M (U.nodeKey hd b i) (U.tableAt i))
    (gaps : Set.range (S.gapKey hd a)=Set.range (U.gapKey hd b)) : S=U := by
  induction S generalizing U X x y f j₀ M with
  | vacant => exact ((U.root_vacant_iff hd b).mp (gaps ▸ Set.mem_range_self (f := BranchShape.gapKey hd .vacant a) ())).symm
  | colony T j J ch ih =>
    cases U with
    | vacant => exact (BranchShape.root_vacant_iff hd _ a).mp (gaps.symm ▸ Set.mem_range_self (f := BranchShape.gapKey hd .vacant b) ())
    | colony V k K sh =>
      obtain ⟨a,ac⟩ := a; obtain ⟨b,bc⟩ := b
      have fit := (realized_cylinder a.property xs.1).2
      have fit' := (realized_cylinder b.property xt.1).2
      obtain rfl := labelled_table_unique hd X f inj T V j k a.val.1 b.val.1 ns.1 nt.1 (ls.1.trans lt.1.symm)
        (hs.1.trans ht.1.symm) (hs.2.trans ht.2.symm) fit fit' ls.2.1 lt.2.1
      obtain rfl : j=k := Subtype.ext (ls.1.trans lt.1.symm)
      obtain rfl := localConfig_unique hd T j X a b xs.1 xt.1 (funext fun i ↦ inj ((ls.2.1 i).symm.trans (lt.2.1 i)))
      obtain rfl : J=K := Subtype.ext ((ms none).trans (mt none).symm)
      apply congrArg (BranchShape.colony T j J); funext i
      let root := a.val.1
      have subgaps : Set.range ((ch i).gapKey hd (ac i))=Set.range ((sh i).gapKey hd (bc i)) := by
        have one {C D : ↥(T.2.1.erase j.val) → BranchShape d} {A : ∀ i, (C i).Assignment hd} {B : ∀ i, (D i).Assignment hd}
            (eq : Set.range (BranchShape.gapKey hd (.colony T j J C) (a,A))=Set.range (BranchShape.gapKey hd (.colony T j J D) (a,B))) :
            Set.range ((C i).gapKey hd (A i)) ⊆ Set.range ((D i).gapKey hd (B i)) := by
          rintro _ ⟨u,rfl⟩
          obtain ⟨⟨i',v⟩,hh⟩ := eq ▸ Set.mem_range_self (f := BranchShape.gapKey hd (.colony T j J C) (a,A)) ⟨i,u⟩
          have he := exit_descendants_injective fit (a₁ := (i',(D i').gapKey hd (B i') v)) (a₂ := (i,(C i).gapKey hd (A i) u)) hh
          obtain rfl := congrArg Prod.fst he
          exact ⟨v,congrArg Prod.snd he⟩
        exact Set.Subset.antisymm (one gaps) (one gaps.symm)
      exact ih i (sh i) (ac i) (bc i) (branchTrees root X i) (tablePort hd T i).outside (tablePort hd T i).inside (fun w ↦ f (root i++w))
        (inj.comp (List.append_right_injective _)) (f []) (fun w ↦ M (root i++w))
        ((ch i).allows_of_accepts hd _ (cs i).1) ((sh i).allows_of_accepts hd _ (ct i).1) (ns.2 i) (nt.2 i)
        (cs i).2 (ct i).2 (xs.2 i) (xt.2 i) (ls.2.2 i) (lt.2.2 i) (fun k ↦ ms (some ⟨i,k⟩)) (fun k ↦ mt (some ⟨i,k⟩)) subgaps

end BRW.Simplified.Dimer
