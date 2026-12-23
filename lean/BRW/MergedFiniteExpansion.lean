module

public import BRW.MergedForestLaw

@[expose] public section

/-! Dec23 §1.4. Extending a network decreases finite resistance.
We work directly with embeddings to allow for changes of vertex type
and for separately labelled parallel edges. -/

noncomputable section
open Finset
open scoped Classical ENNReal
namespace BRW.Merged.Network
open Simplified.Segment
variable {V E W D : Type*} {G : Network V E} {H : Network W D}

structure Expansion (G : Network V E) (H : Network W D)
    (v : V ↪ W) (i : E ↪ D) : Prop where
  ends : ∀ e, H.ends (i e) = Prod.map v v (G.ends e)
  cost : ∀ e, H.c (i e) = G.c e

namespace Expansion
variable {v : V ↪ W} {i : E ↪ D}

def extend (i : E ↪ D) (J : E → ℝ) (f : D) := Function.extend i J 0 f

theorem apply (i : E ↪ D) (J : E → ℝ) (e : E) :
    extend i J (i e) = J e := i.injective.extend_apply _ _ _

theorem zero (i : E ↪ D) (J : E → ℝ) {f : D} (h : f ∉ Set.range i) :
    extend i J f = 0 := Function.extend_apply' _ _ _ h

variable [Fintype E]

theorem energy (h : Expansion G H v i) (J : E → ℝ) :
    H.energy (extend i J) = G.energy J := by
  have hz (f) (hf : f ∉ univ.map i) : extend i J f = 0 :=
    zero i J (fun ⟨e,he⟩ ↦ hf (mem_map.mpr ⟨e,mem_univ _,he⟩))
  rw [H.energy_eq _ _ hz,G.energy_eq _ univ (by simp),sum_map]
  simp only [apply,h.cost]

variable [Fintype D] [Fintype V] [Fintype W]

theorem between (h : Expansion G H v i) (o z : V) (J : E → ℝ) (hj : G.Between o z J) :
    H.Between (v o) (v z) (extend i J) := by
  intro A
  let B := univ.filter (fun x ↦ v x ∈ A)
  have hm (x : V) : x ∈ B ↔ v x ∈ A := by simp [B]
  rw [H.flux_all,← sum_subset (subset_univ (univ.map i))
    (f := fun f ↦ extend i J f * cutSign H.ends A f)
    (fun f _ hf ↦ by rw [zero i J (fun ⟨e,he⟩ ↦ hf (mem_map.mpr ⟨e,mem_univ _,he⟩)),
      zero_mul]),sum_map]
  have hh := hj B
  rw [G.flux_all] at hh
  simpa only [apply,h.ends,Prod.map_fst,Prod.map_snd,cutSign,flag,hm] using hh

theorem resistance (h : Expansion G H v i) (o z : V) :
    H.finiteResistance (v o) (v z) ≤ G.finiteResistance o z := by
  refine le_iInf fun J ↦ le_iInf fun hj ↦ ?_
  exact iInf_le_of_le (extend i J) (iInf_le_of_le (h.between o z J hj) (h.energy J).le)

end Expansion

end BRW.Merged.Network
