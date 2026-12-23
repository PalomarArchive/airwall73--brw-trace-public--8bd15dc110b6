module

public import BRW.MergedForestJoin

@[expose] public section

/-! Signed path crossings in a finite labelled tree. Along an edge of
the tree only its own fundamental cut changes. Hence every prescribed
family of edge differences integrates to a vertex potential. -/

noncomputable section
open Finset
open scoped Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} [Fintype V] (G : Network V E)

def side (F : Finset E) (o : V) : Finset V := univ.filter (G.Same F o)

@[simp] theorem mem_side (F : Finset E) (o x : V) :
    x ∈ G.side F o ↔ G.Same F o x := by simp [side]

def flag (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

theorem side_sign (F : Finset E) (o : V) (e : E) :
    cutSign G.ends (G.side F o) e ≠ 0 ↔ G.Across F o e := by
  by_cases h : G.Same F o (G.ends e).1 <;> by_cases k : G.Same F o (G.ends e).2 <;>
    simp [cutSign,Across,h,k]

def potentialOn (T : Finset E) (o : V) (J : E → ℝ) (x : V) : ℝ :=
  ∑ e ∈ T, J e * cutSign G.ends (G.side (T.erase e) o) e * flag (G.side (T.erase e) o) x

def pathFlow (T : Finset E) (o z : V) (e : E) : ℝ :=
  if G.PathEdge T o z e then cutSign G.ends (G.side (T.erase e) o) e else 0

variable {G} {T : Finset E}

theorem Tree.sign_square (ht : G.Tree T) (o : V) (e : E) (he : e ∈ T) :
    cutSign G.ends (G.side (T.erase e) o) e ^ 2 = 1 := by
  have h : G.Across (T.erase e) o e := by
    by_cases h : G.Same (T.erase e) o (G.ends e).1
    · exact ht.cross (z := (G.ends e).2) ⟨he,fun h₂ ↦ ht.2 e he (h.symm.trans h₂)⟩
    · exact ht.cross (z := (G.ends e).1) ⟨he,h⟩
  have hn := (G.side_sign _ _ _).mpr h
  unfold cutSign at *
  split_ifs at * <;> norm_num at *

theorem Tree.potential_drop (ht : G.Tree T) (o : V) (J : E → ℝ) (e : E) (he : e ∈ T) :
    G.potentialOn T o J (G.ends e).1 - G.potentialOn T o J (G.ends e).2 = J e := by
  unfold potentialOn
  rw [← sum_sub_distrib,sum_eq_single_of_mem e he]
  · rw [← mul_sub,mul_assoc]
    change J e * (cutSign G.ends (G.side (T.erase e) o) e *
      cutSign G.ends (G.side (T.erase e) o) e) = _
    rw [← sq,ht.sign_square o e he,mul_one]
  · intro f _ hf
    have heq := same_flat G (T.erase f) o e (mem_erase.mpr ⟨hf.symm,he⟩)
    simp [flag,heq]

variable [Fintype E]

theorem flux_all (G : Network V E) (B : Finset V) (J : E → ℝ) :
    G.flux B J = ∑ e, J e * cutSign G.ends B e :=
  sum_subset (subset_univ _) fun e _ he ↦ by rw [G.sign_zero he,mul_zero]

theorem Tree.path_drop (ht : G.Tree T) (o z : V) (J : E → ℝ) :
    G.potentialOn T o J o - G.potentialOn T o J z = ∑ e, G.pathFlow T o z e * J e := by
  unfold potentialOn
  rw [← sum_sub_distrib,← sum_subset (subset_univ T)
    (f := fun e ↦ G.pathFlow T o z e * J e)
    (fun e _ he ↦ by simp [pathFlow,PathEdge,he])]
  refine sum_congr rfl fun e he ↦ ?_
  by_cases hz : G.Same (T.erase e) o z <;>
    simp [flag,pathFlow,PathEdge,Same.refl,he,hz,mul_comm]

/-- The path from o to z carries a unit current, including on cuts that
are crossed repeatedly. -/
theorem Tree.path_flux (ht : G.Tree T) (o z : V) (B : Finset V) :
    G.flux B (G.pathFlow T o z) = flag B o - flag B z := by
  rw [G.flux_all,← ht.path_drop o z (cutSign G.ends B)]
  let P (x : V) := G.potentialOn T o (cutSign G.ends B) x - flag B x
  have hf : G.Flat T (fun x ↦ P x = P o) := by
    intro e he
    have h := ht.potential_drop o (cutSign G.ends B) e he
    change _ = flag B (G.ends e).1 - flag B (G.ends e).2 at h
    have heq : P (G.ends e).1 = P (G.ends e).2 := by unfold P; linarith
    exact iff_of_eq (congrArg (fun x ↦ x = P o) heq)
  have he : P z = P o := (ht.1 o z _ hf).mp rfl
  unfold P at he
  linarith

end BRW.Merged.Network
