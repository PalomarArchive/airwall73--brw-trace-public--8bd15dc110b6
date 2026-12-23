module

public import BRW.MergedOrderedTree
import all BRW.MergedOrderedTree

@[expose] public section

/-! Dec23 §§1.1, 1.3. Graph distances in a prefix-closed address tree.
A signed depth gives a lower bound for every walk across a deleted edge. -/

noncomputable section
open SimpleGraph
open scoped Classical
namespace BRW.Merged.Words
open private same_branch from BRW.MergedOrderedTree
variable {T : Words} {u v x y : T}

theorem Child.depth (h : Child u v) : v.val.length = u.val.length + 1 := by
  obtain ⟨i,he⟩ := h
  simp [he]

theorem length_lower (f : T → ℤ)
    (hf : ∀ a b, Child (T := T) a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    (q : (graph T).Walk x y) : f y ≤ f x + q.length := by
  induction q with
  | nil => simp
  | @cons a b c h q ih =>
    have hs : f b ≤ f a + 1 := h.elim (fun he ↦ (hf a b he).1) (fun he ↦ (hf b a he).2)
    rw [Walk.length_cons]
    omega

theorem prefix_upper (hT : Closed T) (hp : u.val <+: v.val) :
    (graph T).dist u v + u.val.length ≤ v.val.length := by
  obtain ⟨w,hw⟩ := v
  change u.val <+: w at hp
  induction w using List.reverseRecOn with
  | nil =>
    have he : u = ⟨[],hw⟩ := Subtype.ext (hp.eq_of_length_le (by simp))
    subst u; simp
  | append_singleton w i ih =>
    by_cases he : u = ⟨w ++ [i],hw⟩
    · subst u; simp
    have hl : u.val.length ≤ w.length := by
      by_contra! hn
      exact he (Subtype.ext (hp.eq_of_length_le (by simp; omega)))
    have hv := hT w i hw
    have ha : (graph T).Adj ⟨w,hv⟩ ⟨w ++ [i],hw⟩ := Or.inl ⟨i,rfl⟩
    have hb := ih hv (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl)
    change (graph T).dist u ⟨w,hv⟩ + u.val.length ≤ w.length at hb
    have hc := ha.reachable.dist_triangle_right u
    rw [dist_eq_one_iff_adj.mpr ha] at hc
    simp only [List.length_append,List.length_singleton]
    omega

theorem prefix_distance (hT : Closed T) (hp : u.val <+: v.val) :
    (graph T).dist u v = v.val.length - u.val.length := by
  have hr : [] ∈ T := by
    obtain ⟨w,hw⟩ := v
    clear hp
    induction w using List.reverseRecOn with
    | nil => exact hw
    | append_singleton w i ih => exact ih (hT w i hw)
  obtain ⟨q,hq⟩ := (is_tree hr hT).connected.exists_walk_length_eq_dist u v
  have he := length_lower (fun a : T ↦ (a.val.length : ℤ))
    (fun _ _ h ↦ by have := h.depth; omega) q
  have hb := prefix_upper hT hp
  omega

def signed (u v x : T) : ℤ :=
  if v.val <+: x.val then x.val.length else 2*(u.val.length:ℤ) - x.val.length

theorem signed_adj (h : Child u v) (a b : T) (he : Child a b) :
    signed u v b ≤ signed u v a + 1 ∧ signed u v a ≤ signed u v b + 1 := by
  have hd := he.depth
  by_cases hs : s(a,b) = s(u,v)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · unfold signed
      split_ifs <;> omega
    · have := h.depth; omega
  have hb := same_branch h he hs
  simp only [signed,hb]
  split <;> omega

theorem across_distance (hT : Closed T) (hr : [] ∈ T) (h : Child u v)
    (ha : u.val <+: x.val) (hb : ¬v.val <+: x.val) (hc : v.val <+: y.val) :
    (graph T).dist x y = (x.val.length-u.val.length)+(y.val.length-u.val.length) := by
  have hd : u.val <+: y.val := by
    obtain ⟨i,he⟩ := h
    exact (show u.val <+: v.val by rw [he]; exact List.prefix_append ..).trans hc
  have ht := (is_tree hr hT).connected
  have hu := ht.dist_triangle (u := x) (v := u) (w := y)
  rw [SimpleGraph.dist_comm (u := x) (v := u),prefix_distance hT ha,prefix_distance hT hd] at hu
  obtain ⟨q,hq⟩ := ht.exists_walk_length_eq_dist x y
  have hl := length_lower (signed u v) (signed_adj h) q
  rw [signed,signed,ite_eq_left hc,ite_eq_right hb] at hl
  have := ha.length_le
  have := hd.length_le
  omega

end BRW.Merged.Words
