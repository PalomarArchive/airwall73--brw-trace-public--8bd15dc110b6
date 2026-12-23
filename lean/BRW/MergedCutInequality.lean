module

public import BRW.MergedCurrent

@[expose] public section

/-! Dec23 §2.2. Single-cut energy, its equality case, and summation
over a disjoint family. All sums are over edge labels. -/

noncomputable section
open Finset
open scoped ENNReal Classical

namespace BRW.Merged.Network
open Simplified.Segment
variable {V E : Type*} (G : Network V E)

def boundary (A : Finset V) :=
  (G.edgesAt A).filter fun e ↦ cutSign G.ends A e ≠ 0

theorem mem_boundary (A : Finset V) (e : E) :
    e ∈ G.boundary A ↔ cutSign G.ends A e ≠ 0 := by
  rw [boundary, mem_filter]
  exact and_iff_right_of_imp fun h ↦ Classical.byContradiction fun he ↦ h (G.sign_zero he)

theorem sign_sq {A : Finset V} {e : E} (h : e ∈ G.boundary A) :
    cutSign G.ends A e ^ 2 = 1 := by
  rw [G.mem_boundary,cutSign] at h
  unfold cutSign
  split_ifs at * <;> norm_num at *

theorem kappa_eq (A : Finset V) : G.kappa A = ∑ e ∈ G.boundary A, G.c e := by
  simp [boundary,kappa,sum_filter,ite_not]

theorem flux_boundary (A : Finset V) (J : E → ℝ) :
    G.flux A J = ∑ e ∈ G.boundary A, cutSign G.ends A e * J e := by
  rw [boundary,sum_filter,flux]
  apply sum_congr rfl
  intro e _
  by_cases he : cutSign G.ends A e = 0 <;> simp [he,mul_comm]

/-- This also applies when one of the sets of edges or vertices is empty. -/
theorem flux_sq_le (A : Finset V) (J : E → ℝ) :
    G.flux A J ^ 2 ≤ G.kappa A * ∑ e ∈ G.boundary A, J e ^ 2 / G.c e := by
  rw [G.flux_boundary,G.kappa_eq]
  refine (G.weighted_cs _ _ _).trans_eq ?_
  congr 1
  exact sum_congr rfl fun e he ↦ by rw [G.sign_sq he,mul_one]

variable {G} {o : V} {J : E → ℝ} {A : Finset V}

theorem UnitFlow.cut_bound (h : G.UnitFlow o J) (ho : o ∈ A) :
    0 < G.kappa A ∧ 1 / G.kappa A ≤ ∑ e ∈ G.boundary A, J e ^ 2 / G.c e := by
  have hb := G.flux_sq_le A J
  rw [(G.unitFlow_iff_flux _ _).mp h, ite_eq_left ho, one_pow] at hb
  have hp : 0 < G.kappa A := (G.kappa_nonneg A).lt_of_ne fun he ↦ by
    rw [← he, zero_mul] at hb
    norm_num at hb
  exact ⟨hp, (div_le_iff₀ hp).mpr (by rwa [mul_comm])⟩

theorem cut_equality (h : ∀ e ∈ G.boundary A, J e = G.cutCurrent A e) :
    (∑ e ∈ G.boundary A, J e ^ 2 / G.c e) = 1 / G.kappa A := by
  calc
    _ = ∑ e ∈ G.boundary A, G.c e / G.kappa A ^ 2 := by
      apply sum_congr rfl
      intro e he
      rw [h e he,cutCurrent,mul_pow,G.sign_sq he,mul_one,div_pow,div_right_comm]
      rw [sq, mul_div_cancel_left₀ _ (G.pos e).ne']
    _ = _ := by
      rw [← sum_div, ← G.kappa_eq]
      by_cases hk : G.kappa A = 0
      · simp [hk]
      · field_simp

theorem UnitFlow.nash_williams (h : G.UnitFlow o J) {ι : Type*} (S : ι → Finset V)
    (ho : ∀ i, o ∈ S i) (hd : Pairwise fun i j ↦ Disjoint (G.boundary (S i)) (G.boundary (S j))) :
    (∑' i, ENNReal.ofReal (1 / G.kappa (S i))) ≤ G.energy J := by
  refine ENNReal.summable.tsum_le_of_sum_le fun I ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg zero_le_one (G.kappa_nonneg (S i)))]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (G.local_le_energy J
    (I.biUnion fun i ↦ G.boundary (S i)))
  rw [sum_biUnion (fun _ _ _ _ hne ↦ hd hne)]
  exact sum_le_sum fun i _ ↦ (h.cut_bound (ho i)).2

end BRW.Merged.Network
