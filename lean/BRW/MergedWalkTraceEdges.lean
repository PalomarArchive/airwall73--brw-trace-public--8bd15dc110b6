module

public import BRW.MergedWalkTests
public import BRW.MergedConnected

@[expose] public section

/-! The trace has the visited sites as vertices. Give each non-loop
unordered edge the label of its first traversal, ignoring repetitions
and holding times. This does not require bounded degree of the chain. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace BRW.Merged.WalkTrace
variable {V : Type*} {w : ℕ → V}

abbrev Site (w : ℕ → V) := ↥(Set.range w)
def atTime (w : ℕ → V) (n : ℕ) : Site w := ⟨w n,n,rfl⟩
def key (w : ℕ → V) (n : ℕ) := s(w n,w (n+1))

def Fresh (w : ℕ → V) (n : ℕ) :=
  w n ≠ w (n+1) ∧ ∀ i < n, key w i ≠ key w n

abbrev Edge (w : ℕ → V) := {n // Fresh w n}

theorem keys_inj {e f : Edge w} (he : key w e.val = key w f.val) : e = f := by
  apply Subtype.ext
  rcases lt_trichotomy e.val f.val with h|h|h
  · exact (f.property.2 _ h he).elim
  · exact h
  · exact (e.property.2 _ h he.symm).elim

theorem first {x y : V} (hn : x ≠ y) (h : ∃ n, key w n = s(x,y)) :
    ∃ e : Edge w, key w e.val = s(x,y) := by
  have he := Nat.find_spec h
  refine ⟨⟨Nat.find h,?_,fun i hi hi' ↦ Nat.find_min h hi (hi'.trans he)⟩,he⟩
  intro heq
  have he' : s(w (Nat.find h),w (Nat.find h+1)) = s(x,y) := he
  rcases Sym2.eq_iff.mp he' with r|r
  · exact hn (r.1.symm.trans (heq.trans r.2))
  · exact hn (r.2.symm.trans (heq.symm.trans r.1))

theorem Escapes.incident (hw : Escapes w) (x : Site w) :
    {e : Edge w | atTime w e.val = x ∨ atTime w (e.val+1) = x}.Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hw x.val)
  have hf : Set.Finite {e : Edge w | e.val < n} :=
    (Set.finite_Iio n).preimage Subtype.val_injective.injOn
  refine hf.subset fun e he ↦ show e.val < n from lt_of_not_ge fun h ↦ ?_
  rcases he with he|he
  · exact hn _ h (congrArg Subtype.val he)
  · exact hn (e.val+1) (by omega) (congrArg Subtype.val he)

def graph (hw : Escapes w) : Network (Site w) (Edge w) where
  ends e := (atTime w e.val,atTime w (e.val+1))
  inc x := (hw.incident x).toFinset
  mem_inc x _ := (hw.incident x).mem_toFinset
  c _ := 1
  pos _ := one_pos

theorem adj (hw : Escapes w) (x y : Site w) :
    (graph hw).Adj x y ↔ x ≠ y ∧ ∃ n, key w n = s(x.val,y.val) := by
  rw [(graph hw).adj_iff]
  constructor
  · rintro ⟨e,he⟩
    have he' : (w e.val = x.val ∧ w (e.val+1) = y.val) ∨
        (w e.val = y.val ∧ w (e.val+1) = x.val) := by
      simpa only [Prod.ext_iff,graph,Subtype.ext_iff,atTime] using he
    exact ⟨fun h ↦ e.property.1 (by rw [h] at he'; grind),
      e.val,Sym2.eq_iff.mpr he'⟩
  · rintro ⟨hne,n,hn⟩
    obtain ⟨e,h⟩ := first (w := w) (x := x.val) (y := y.val)
      (fun h ↦ hne (Subtype.ext h)) ⟨n,hn⟩
    refine ⟨e,?_⟩
    simpa only [Prod.ext_iff,graph,Subtype.ext_iff,atTime] using Sym2.eq_iff.mp h

end BRW.Merged.WalkTrace
