module

public import BRW.MergedWordDistance
public import BRW.MergedRootComponent
public import BRW.Bush

@[expose] public section

/-! Dec23 §1.1. Deleting every spine edge in the ordered tree gives
precisely the bushes. Removing just one gives the initial union of bushes. -/

noncomputable section
open SimpleGraph
open scoped Classical
namespace BRW.Merged.Scale
open Words

abbrev family (g : KestenSample) : Words := kestenTree g
abbrev vertex (g : KestenSample) (n : ℕ) : family g :=
  ⟨spine g n,spine_mem_kestenTree g n⟩
def link (g : KestenSample) (n : ℕ) := s(vertex g n,vertex g (n+1))

theorem spine_child (g : KestenSample) (i : ℕ) : Child (vertex g i) (vertex g (i+1)) :=
  ⟨(g.1 i).2.val,rfl⟩

theorem spine_component (g : KestenSample) (n : ℕ) (x : family g) :
    ((graph (family g)).deleteEdges {link g n}).Reachable (vertex g 0) x ↔
      ¬ spine g (n+1) <+: x.val :=
  root_component (root_mem_ordinaryTree (kestenDegree g)) (ordinary_closed _) (spine_child g n) x

def detached (g : KestenSample) := (graph (family g)).deleteEdges (Set.range (link g))

theorem bush_component (g : KestenSample) (i : ℕ) (x : family g) :
    (detached g).Reachable (vertex g i) x ↔ x.val ∈ bush g i := by
  constructor
  · intro h
    have he (j : ℕ) : spine g (j+1) <+: spine g i ↔ spine g (j+1) <+: x.val := by
      apply separates (spine_child g j) (w := vertex g i)
      have hs : {link g j} ⊆ Set.range (link g) := Set.singleton_subset_iff.mpr ⟨j,rfl⟩
      exact h.mono (deleteEdges_anti hs)
    refine ⟨x.property,?_,fun hp ↦ (spine_mem_bush g i).2.2 ((he i).mpr hp)⟩
    cases i with
    | zero => exact List.nil_prefix
    | succ j => exact (he j).mp (List.prefix_refl _)
  · obtain ⟨w,hw⟩ := x
    intro hb
    obtain ⟨hw',hp,hn⟩ := hb
    clear hw'
    change spine g i <+: w at hp
    change ¬ spine g (i+1) <+: w at hn
    induction w using List.reverseRecOn with
    | nil =>
      have h : spine g i = [] := hp.eq_of_length_le (by simp)
      rw [show (⟨[],hw⟩ : family g) = vertex g i from Subtype.ext h.symm]
    | append_singleton w j ih =>
      by_cases he : w ++ [j] = spine g i
      · rw [show (⟨w ++ [j],hw⟩ : family g) = vertex g i from Subtype.ext he]
      have hl : (spine g i).length ≤ w.length := by
        by_contra! h
        exact he (hp.eq_of_length_le (by simp only [List.length_append,List.length_singleton]; omega)).symm
      have ht : w ∈ family g := ordinary_closed (kestenDegree g) w j hw
      have hs := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl
      have hh : ¬ spine g (i+1) <+: w := fun ha ↦ hn (ha.trans (List.prefix_append _ _))
      refine (ih ht hs hh).trans (Adj.reachable ?_)
      refine deleteEdges_adj.mpr ⟨Or.inl ⟨j,rfl⟩,?_⟩
      rintro ⟨m,hm⟩
      have hm' : m+1 = (w ++ [j]).length ∧ spine g (m+1) = w ++ [j] := by
        rcases Sym2.eq_iff.mp hm with h|h
        · have hy : spine g (m+1) = w ++ [j] := congrArg Subtype.val h.2
          exact ⟨by rw [← hy,length_spine],hy⟩
        · have h₁ : spine g m = w ++ [j] := congrArg Subtype.val h.1
          have h₂ : spine g (m+1) = w := congrArg Subtype.val h.2
          have h₃ := congrArg List.length h₁
          have h₄ := congrArg List.length h₂
          simp at h₃ h₄
          omega
      rw [length_spine] at hl
      have hi : i+1 ≤ m+1 := by simp at hm'; omega
      exact hn (hm'.2 ▸ spine_prefix g hi)

end BRW.Merged.Scale
