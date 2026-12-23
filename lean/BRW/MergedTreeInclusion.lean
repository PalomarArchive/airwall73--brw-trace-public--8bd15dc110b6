module

public import BRW.MergedFiniteExpansion

@[expose] public section

/-! Dec23 §1.4. The inclusion probability of one edge is its
conductance times the effective resistance between its ends. -/

noncomputable section
open Finset
open scoped Classical ENNReal
namespace BRW.Merged.Network
variable {V E W D : Type*} [Fintype V] [Fintype E] (G : Network V E)

def forcedMass (S : Finset E) : ℝ :=
  ∑ T ∈ G.trees, if S ⊆ T then G.mass T else 0

def inclusion (S : Finset E) := G.forcedMass S / G.treeTotal

omit [Fintype V] in
theorem forcedMass_empty : G.forcedMass ∅ = G.treeTotal := by
  simp [forcedMass,treeTotal]

omit [Fintype V] in
theorem forcedMass_nonneg (S : Finset E) : 0 ≤ G.forcedMass S :=
  sum_nonneg (fun T _ ↦ by split <;> first | exact le_rfl | exact (G.mass_pos T).le)

omit [Fintype V] in
theorem inclusion_mono (hc : G.Connected) {S T : Finset E} (h : S ⊆ T) :
    G.inclusion T ≤ G.inclusion S := by
  apply div_le_div_of_nonneg_right _ (treeTotal_pos hc).le
  refine sum_le_sum fun F _ ↦ ?_
  by_cases ht : T ⊆ F
  · simp [ht,h.trans ht]
  rw [ite_eq_right ht]
  split <;> first | exact le_rfl | exact (G.mass_pos F).le

theorem edge_inclusion (hc : G.Connected) (e : E) :
    G.inclusion {e} = G.c e *
      (G.finiteResistance (G.ends e).1 (G.ends e).2).toReal := by
  let a := (G.ends e).1
  let b := (G.ends e).2
  have ha (T) (hT : T ∈ G.trees) : G.PathEdge T a b e ↔ e ∈ T :=
    ⟨fun h ↦ h.1,fun h ↦ ⟨h,(mem_trees.mp hT).2 e h⟩⟩
  have hb (F) (hF : F ∈ G.forests a b) : G.Across F a e :=
    fun h ↦ (mem_forests.mp hF).2.1 (h.mp (Same.refl _))
  have hp : 0 ≤ G.forestRatio a b :=
    div_nonneg (sum_nonneg fun T _ ↦ (G.mass_pos T).le) (treeTotal_pos hc).le
  rw [G.kirchhoff _ _ hc,ENNReal.toReal_ofReal hp,forestRatio,← mul_div_assoc,mul_sum]
  unfold inclusion forcedMass
  congr 1
  have hh := G.rejoin_sum a b e (fun _ ↦ 1)
  refine Eq.trans (sum_congr rfl fun T hT ↦ ?_) (hh.trans (sum_congr rfl (fun F hf ↦ ?_)))
  · simp [ha T hT]
  · simp [hb F hf]

variable {G} [Fintype W] [Fintype D] {H : Network W D} {v : V ↪ W} {i : E ↪ D}

theorem Expansion.edge (h : Expansion G H v i) (hc : G.Connected) (hd : H.Connected) (e : E) :
    H.inclusion {i e} ≤ G.inclusion {e} := by
  rw [H.edge_inclusion hd,G.edge_inclusion hc,h.ends,h.cost,Prod.map_fst,Prod.map_snd]
  apply mul_le_mul_of_nonneg_left _ (G.pos e).le
  apply ENNReal.toReal_mono _ (h.resistance _ _)
  rw [G.kirchhoff _ _ hc]
  exact ENNReal.ofReal_ne_top

end BRW.Merged.Network
