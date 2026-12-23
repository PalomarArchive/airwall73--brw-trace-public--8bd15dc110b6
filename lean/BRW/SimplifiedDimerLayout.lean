module

public import BRW.SimplifiedDimerShapeCodes

@[expose] public section

/-! Intrinsic neighbour-rank labels of a fully prescribed shape. This
test uses only its finite tables and node ordering, and agrees with the
address-dependent rank labels on every actual assigned tree. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical
namespace BRW.Simplified.Dimer
variable {d : ℕ} [NeZero d]

/-- The rank observed on entering a child: its first real node, or the separate rank of the hidden formal exit. -/
def BranchShape.firstRank : (S : BranchShape d) → (S.Nodes → ℕ) → ℕ → ℕ
  | .vacant,_,gap => gap
  | .colony _ _ _ _,rank,_ => rank none

/-- Neighbour-name incidence convention, checked simultaneously at every physical row of an ordered shape without referring to a particle configuration. -/
def BranchShape.rankLayout : (S : BranchShape d) → (S.Nodes → ℕ) → ℕ → ℕ → Prop
  | .vacant,_,_,_ => True
  | .colony _ j _ ch,rank,incoming,gap =>
    j.val=incoming ∧ ∀ i,
      i.val=(ch i).firstRank (fun u ↦ rank (some ⟨i,u⟩)) gap ∧
      (ch i).rankLayout (fun u ↦ rank (some ⟨i,u⟩)) (rank none) gap

/-- On an assigned shape the first rank is the rank of the root address, including the one possible formal-slot address. -/
theorem BranchShape.firstRank_keys (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd) (f : List ℕ → ℕ) (g : ℕ)
    (vacancy : ∀ u, f (S.gapKey hd a u)=g) :
    S.firstRank (fun v ↦ f (S.nodeKey hd a v)) g=f [] := by
  cases S with
  | vacant => exact (vacancy ()).symm
  | colony _ _ _ _ => rfl

/-- For all real configurations the intrinsic rank convention is exactly the one computed from the actual addresses; every vacant incidence retains its formal rank. -/
theorem BranchShape.rankLayout_iff (hd : 2≤d) (S : BranchShape d) (a : S.Assignment hd)
    (f : List ℕ → ℕ) (incoming g : ℕ) (vacancy : ∀ u, f (S.gapKey hd a u)=g) :
    S.rankLayout (fun v ↦ f (S.nodeKey hd a v)) incoming g ↔ S.labelled hd a f incoming := by
  induction S generalizing f incoming with
  | vacant => rfl
  | colony T j J ch ih =>
    let h (i) (u) := f (a.1.val.1 i++u)
    have child (i) (v) : h i ((ch i).gapKey hd (a.2 i) v)=g := vacancy ⟨i,v⟩
    have first i := (ch i).firstRank_keys hd (a.2 i) (h i) g (child i)
    simp only [h,List.append_nil] at first
    change (j.val=incoming ∧ ∀ i, i.val=(ch i).firstRank _ g ∧ (ch i).rankLayout _ (f []) g) ↔
      j.val=incoming ∧ (∀ i, i.val=f (a.1.val.1 i)) ∧ ∀ i, (ch i).labelled hd (a.2 i) (h i) (f [])
    refine and_congr_right fun _ ↦ ⟨fun rows ↦ ⟨fun i ↦ (rows i).1.trans (first i),fun i ↦ (ih i (a.2 i) (h i) (f []) (child i)).mp (rows i).2⟩,?_⟩
    rintro ⟨key,desc⟩ i
    exact ⟨(key i).trans (first i).symm,(ih i (a.2 i) (h i) (f []) (child i)).mpr (desc i)⟩

end BRW.Simplified.Dimer
