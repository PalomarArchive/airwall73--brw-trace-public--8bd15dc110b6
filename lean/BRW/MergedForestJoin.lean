module

public import BRW.MergedForestCuts

@[expose] public section

/-! Rejoining the separating forest and counting every marked tree
exactly once. Connectivity is the path-based condition from Lemma 2.1. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Merged.Network

variable {V E : Type*} {G : Network V E} {F T : Finset E} {o z : V} {e : E}

def Across (G : Network V E) (F : Finset E) (o : V) (e : E) :=
  ¬(G.Same F o (G.ends e).1 ↔ G.Same F o (G.ends e).2)

theorem Across.separate (h : G.Across F o e) : ¬ G.Same F (G.ends e).1 (G.ends e).2 :=
  fun he ↦ h ⟨fun h₁ ↦ h₁.trans he,fun h₂ ↦ h₂.trans he.symm⟩

theorem Across.notMem (h : G.Across F o e) : e ∉ F := fun he ↦ h.separate (same_ends he)

theorem Tree.cross (h : G.Tree T) (hp : G.PathEdge T o z e) :
    G.Across (T.erase e) o e := by
  intro hc
  have hf : G.Flat T (G.Same (T.erase e) o) := by
    intro f hm
    by_cases he : f = e
    · subst f; exact hc
    exact same_flat _ _ _ f (mem_erase.mpr ⟨he,hm⟩)
  exact hp.2 ((h.1 o z _ hf).mp (Same.refl o))

theorem Separates.join (h : G.Separates F o z) (he : G.Across F o e) :
    G.Tree (insert e F) ∧ G.PathEdge (insert e F) o z e := by
  have hs : F ⊆ insert e F := subset_insert _ _
  have hn := same_ends (G := G) (mem_insert_self e F)
  have hc : G.Same (insert e F) o z := by
    rcases h.2.2 (G.ends e).1 with ha|ha <;> rcases h.2.2 (G.ends e).2 with hb|hb
    · exact (he.separate (ha.symm.trans hb)).elim
    · exact ((ha.mono hs).trans hn).trans (hb.mono hs).symm
    · exact ((hb.mono hs).trans hn.symm).trans (ha.mono hs).symm
    · exact (he.separate (ha.symm.trans hb)).elim
  have hk (v : V) : G.Same (insert e F) o v :=
    (h.2.2 v).elim (fun hv ↦ hv.mono hs) (fun hv ↦ hc.trans (hv.mono hs))
  exact ⟨⟨fun x y ↦ (hk x).symm.trans (hk y),h.1.join he.separate⟩,
    mem_insert_self _ _,by rw [erase_insert he.notMem]; exact h.2.1⟩

variable [Fintype E]

def trees (G : Network V E) := univ.powerset.filter G.Tree

def forests (G : Network V E) (o z : V) := univ.powerset.filter (fun F ↦ G.Separates F o z)

@[simp] theorem mem_trees : T ∈ G.trees ↔ G.Tree T := by simp [trees]

@[simp] theorem mem_forests : F ∈ G.forests o z ↔ G.Separates F o z := by simp [forests]

theorem trees_nonempty (h : G.Connected) : G.trees.Nonempty := by
  have hU : G.Spans univ := by
    intro x y
    rw [same_iff]
    have he : G.Joined univ = G.Adj := by
      funext a b
      apply propext
      simp [Joined,adj_iff]
    rw [he]
    exact h x y
  let L : Finset (Finset E) := univ.powerset.filter G.Spans
  have hu : univ ∈ L := by simp [L,hU]
  obtain ⟨T,hT,hmin⟩ := exists_min_image L card ⟨_,hu⟩
  have hsp := (mem_filter.mp hT).2
  refine ⟨T,mem_trees.mpr ⟨hsp,?_⟩⟩
  intro f hf he
  have hsub : G.Spans (T.erase f) := by
    intro x y A ha
    apply hsp x y A
    intro e hm
    by_cases hh : e = f
    · subst e; exact he A ha
    exact ha _ (mem_erase.mpr ⟨hh,hm⟩)
  exact (card_erase_lt_of_mem hf).not_ge (hmin _ (by simp [L,hsub]))

def mass (G : Network V E) (F : Finset E) := ∏ e ∈ F, G.c e

theorem mass_pos (G : Network V E) (F : Finset E) : 0 < G.mass F :=
  prod_pos fun e _ ↦ G.pos e

def treeTotal (G : Network V E) := ∑ T ∈ G.trees, G.mass T

theorem treeTotal_pos (h : G.Connected) : 0 < G.treeTotal :=
  sum_pos (fun T _ ↦ G.mass_pos T) (trees_nonempty h)

/-- For a specified deleted edge the bijection is erase/insert.
The product on each forest is common to all its possible joins. -/
theorem rejoin_sum (G : Network V E) (o z : V) (e : E) (f : Finset E → ℝ) :
    (∑ T ∈ G.trees, if G.PathEdge T o z e then G.mass T * f (T.erase e) else 0) =
      ∑ F ∈ G.forests o z, if G.Across F o e then G.c e * G.mass F * f F else 0 := by
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun T _ ↦ T.erase e) (fun F _ ↦ insert e F) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨ht,hp⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_forests.mpr ((mem_trees.mp ht).cut hp),(mem_trees.mp ht).cross hp⟩
  · intro F hF
    obtain ⟨hf,he⟩ := mem_filter.mp hF
    obtain ⟨ht,hp⟩ := (mem_forests.mp hf).join he
    exact mem_filter.mpr ⟨mem_trees.mpr ht,hp⟩
  · exact fun T hT ↦ insert_erase (mem_filter.mp hT).2.1
  · exact fun F hF ↦ erase_insert (mem_filter.mp hF).2.notMem
  · intro T hT
    have he := (mem_filter.mp hT).2.1
    rw [mass,mass,mul_prod_erase _ _ he]

end BRW.Merged.Network
