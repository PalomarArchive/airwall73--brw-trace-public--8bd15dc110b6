module

public import BRW.SimplifiedDimerTreeBranches

@[expose] public section

/-! Index all outgoing rows by distinct real children and the one
possible formal slot. The index uses the original neighbour-name ranks. -/

noncomputable section
open MeasureTheory LatticeProb Finset SimpleGraph
open scoped Classical
namespace BRW.Simplified.Dimer.NamedTreeInventory
variable {n d : ℕ} [NeZero d] {hd : 2≤d} (T : NamedTreeInventory hd n)

/-- Rows in the marked port table other than the actual incoming rank. -/
abbrev Out (i : Fin n) := ↥((T.table i).2.1.erase (T.entrance i))

/-- Every outgoing rank is either a real child rank or the hidden formal vacancy at the tip. -/
def outEquiv (i : Fin n) : T.Out i ≃ T.Children i ⊕ PLift (i=T.tip) := by
  let idx : T.Children i ⊕ PLift (i=T.tip) → T.Out i
    | .inl k => ⟨k.val.val,(T.exits_iff i _).mpr (.inl ⟨k.val,k.property.1,rfl,k.property.2⟩)⟩
    | .inr h => ⟨n+1,(T.exits_iff i _).mpr (.inr ⟨h.down,rfl⟩)⟩
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg Subtype.val eq)))
    · have h : a.val.val=n+1 := congrArg Subtype.val eq; have := a.val.isLt; omega
    · have h : n+1=b.val.val := congrArg Subtype.val eq; have := b.val.isLt; omega
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have onto : Function.Surjective idx := by
    rintro ⟨l,hl⟩
    rcases (T.exits_iff i l).mp hl with ⟨w,hw,rfl,hout⟩ | ⟨hh,rfl⟩
    · exact ⟨.inl ⟨w,hw,hout⟩,rfl⟩
    · exact ⟨.inr ⟨hh⟩,rfl⟩
  exact (Equiv.ofBijective idx ⟨inj,onto⟩).symm

/-- Decode the original numerical port of an outgoing real or formal index. -/
theorem out_rank (i : Fin n) (l : T.Out i) : l.val=(T.outEquiv i l).elim (fun k ↦ k.val.val) (fun _ ↦ n+1) := by
  obtain ⟨k,rfl⟩ := (T.outEquiv i).symm.surjective l
  rw [Equiv.apply_symm_apply]
  cases k <;> rfl

/-- A nonroot real vertex lies below the unique immediate child on its path from the root. -/
theorem below_root (i : Fin n) : (T.path T.root).support <+: (T.path i).support := by
  rw [← (T.path_unique T.root).2 Walk.nil Walk.IsPath.nil]
  rw [← (T.path i).cons_tail_support]; exact List.singleton_prefix_cons_iff.mpr rfl

/-- Reading the name-index of a real descendant below the root enumerates the whole finite tree without repetition. -/
def rootBelowEquiv : T.Below T.root ≃ Fin n :=
  ⟨Subtype.val,fun u ↦ ⟨u,T.below_root u⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

end BRW.Simplified.Dimer.NamedTreeInventory
