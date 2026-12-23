module

public import BRW.MergedForestExchange

@[expose] public section

/-! §2.2, the weighted triangle. Vertices 0,1,2 are o,a,z and
edge labels 0,1,2 are oa,az,oz respectively. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Triangle
open Network Simplified.Segment

def endpoints (e : Fin 3) : Fin 3 × Fin 3 :=
  if e = 0 then (0,1) else if e = 1 then (1,2) else (0,2)

def graph : Network (Fin 3) (Fin 3) where
  ends := endpoints
  inc x := univ.filter fun e ↦ (endpoints e).1 = x ∨ (endpoints e).2 = x
  mem_inc _ _ := by simp
  c e := if e = 2 then 2 else 1
  pos _ := by split <;> norm_num

theorem connected : graph.Connected := by
  intro x y
  by_cases h : x = y
  · subst y
    exact .refl
  apply Relation.ReflTransGen.single
  rw [graph.adj_iff]
  fin_cases x <;> fin_cases y <;>
    first | exact (h rfl).elim | exact ⟨0,.inl rfl⟩ | exact ⟨0,.inr rfl⟩ |
      exact ⟨1,.inl rfl⟩ | exact ⟨1,.inr rfl⟩ | exact ⟨2,.inl rfl⟩ | exact ⟨2,.inr rfl⟩

theorem edge_not_loop (e : Fin 3) : (graph.ends e).1 ≠ (graph.ends e).2 := by
  fin_cases e <;> change (endpoints _).1 ≠ (endpoints _).2 <;> decide

theorem acyclic (e : Fin 3) : graph.Forest {e} := by
  intro f hf h
  obtain rfl := mem_singleton.mp hf
  have he := (h (fun x ↦ (graph.ends f).1 = x) (by simp [Flat])).mp rfl
  exact edge_not_loop _ he

theorem separates_left : graph.Separates {0} 0 2 := by
  refine ⟨acyclic _,fun h ↦ ?_,fun x ↦ ?_⟩
  · have e := (h (fun x ↦ x ≠ 2) (by norm_num [Flat,graph,endpoints])).mp (by decide)
    exact e rfl
  · fin_cases x
    · exact Or.inl (.refl _)
    · exact Or.inl (same_ends (G := graph) (e := 0) (mem_singleton_self _))
    · exact Or.inr (.refl _)

theorem separates_right : graph.Separates {1} 0 2 := by
  refine ⟨acyclic _,fun h ↦ ?_,fun x ↦ ?_⟩
  · exact (show (2 : Fin 3) ≠ 0 by decide) ((h (fun x ↦ x = 0)
      (by norm_num [Flat,graph,endpoints])).mp rfl)
  · fin_cases x
    · exact Or.inl (.refl _)
    · exact Or.inr (same_ends (G := graph) (e := 1) (mem_singleton_self _)).symm
    · exact Or.inr (.refl _)

theorem all_forests : graph.forests 0 2 = {{0},{1}} := by
  ext F
  rw [mem_forests,mem_insert,mem_singleton]
  refine ⟨fun h ↦ ?_,by rintro (rfl|rfl); exact separates_left; exact separates_right⟩
  have h2 : (2 : Fin 3) ∉ F := fun a ↦ h.2.1 (same_ends (G := graph) (e := 2) a)
  have h01 (a : (0 : Fin 3) ∈ F) (b : (1 : Fin 3) ∈ F) : False :=
    h.2.1 ((same_ends (G := graph) a).trans (same_ends (G := graph) b))
  by_cases h0 : 0 ∈ F
  · have h1 : (1 : Fin 3) ∉ F := h01 h0
    left
    ext e
    fin_cases e <;> simp [h0,h1,h2]
  by_cases h1 : 1 ∈ F
  · right
    ext e
    fin_cases e <;> simp [h0,h1,h2]
  have a : graph.Flat F (fun x ↦ x = 1) := by
    intro e he
    fin_cases e <;> simp [h0,h1,h2] at he
  rcases h.2.2 1 with x|x
  · exact absurd ((x _ a).mpr rfl) (by decide)
  · exact absurd ((x _ a).mpr rfl) (by decide)

theorem sides : graph.side {0} 0 = {0,1} ∧ graph.side {1} 0 = {0} := by
  have h01 : graph.Same {0} 0 1 := same_ends (G := graph) (e := 0) (mem_singleton_self _)
  have h12 : graph.Same {1} 1 2 := same_ends (G := graph) (e := 1) (mem_singleton_self _)
  have h1 : ¬ graph.Same {1} 0 1 := fun h ↦ separates_right.2.1 (h.trans h12)
  constructor <;> ext x <;> fin_cases x <;>
    simp [Same.refl,h01,h1,separates_left.2.1,separates_right.2.1]

theorem mean_ratio :
    graph.meanTreePath 0 2 0 = 1 / graph.treeTotal ∧
    graph.meanTreePath 0 2 1 = 1 / graph.treeTotal ∧
    graph.meanTreePath 0 2 2 = 4 / graph.treeTotal := by
  have hn : ({0} : Finset (Fin 3)) ∉ ({{1}} : Finset (Finset (Fin 3))) := by decide
  simp only [mean_forest,all_forests,sum_insert hn,sum_singleton,sides.1,sides.2]
  norm_num [cutSign,mass,graph,endpoints]

theorem total : graph.treeTotal = 5 := by
  have h := graph.mean_between 0 2 connected {0}
  rw [flux_all,show (univ : Finset (Fin 3)) = {0,1,2} by decide] at h
  simp only [sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),sum_singleton,
    mean_ratio.1,mean_ratio.2.1,mean_ratio.2.2] at h
  have hp := graph.treeTotal_pos connected
  norm_num [cutSign,flag,show graph.ends = endpoints from rfl,endpoints] at h
  field_simp at h
  linarith

theorem currents :
    graph.meanTreePath 0 2 0 = 1/5 ∧ graph.meanTreePath 0 2 1 = 1/5 ∧
    graph.meanTreePath 0 2 2 = 4/5 :=
  by simpa only [total] using mean_ratio

theorem energy : graph.energy (graph.meanTreePath 0 2) = ENNReal.ofReal (2/5) := by
  rw [graph.mean_energy 0 2 connected,forestRatio,all_forests,total]
  norm_num [mass,graph]

theorem probabilities :
    (∑ e, graph.joinMass {0} 0 e) / graph.treeTotal = 3/5 ∧
    (∑ e, graph.joinMass {1} 0 e) / graph.treeTotal = 3/5 ∧
    graph.kappa (graph.side {0} 0) = 3 ∧ graph.kappa (graph.side {1} 0) = 3 := by
  rw [← graph.total_cross,← graph.total_cross]
  simp only [join_mass,← side_sign,sides.1,sides.2,total]
  norm_num [Fin.sum_univ_succ,cutSign,graph,mass,endpoints]

end BRW.Merged.Triangle
