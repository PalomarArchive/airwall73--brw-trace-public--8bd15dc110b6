module

public import BRW.MergedPairing

@[expose] public section

/-! A recurrence criterion on networks. Uniformly bounded Dirichlet
energy of compact tests equal to one on an arbitrary finite core rules
out a finite-energy unit flow. The current energy outside its own
finite core can be made arbitrarily small. -/

noncomputable section
open Finset Filter
open scoped Classical ENNReal Topology
namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

theorem away {J : E → ℝ} (h : G.energy J < ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset E, ∀ D : Finset E, Disjoint F D → (∑ e ∈ D, J e ^ 2 / G.c e) < ε := by
  have hs := G.energy_sum h
  have ht : Tendsto (fun F : Finset E ↦ ∑ e ∈ F, J e ^ 2 / G.c e)
      atTop (𝓝 (G.energy J).toReal) := hs
  obtain ⟨F,hF⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  refine ⟨F,fun D hD ↦ ?_⟩
  have hl := hs.summable.sum_le_tsum (F ∪ D) (fun e _ ↦
    div_nonneg (sq_nonneg (J e)) (G.pos e).le)
  rw [sum_union hD,hs.tsum_eq] at hl
  change (G.energy J).toReal - ε < ∑ e ∈ F, J e ^ 2 / G.c e at hF
  linarith

def BoundedTests := ∃ C : ℝ, 0 < C ∧ ∀ S : Finset V,
  ∃ (v : V → ℝ) (A : Finset V), (∀ x ∈ S, v x = 1) ∧ (∀ x ∉ A, v x = 0) ∧
    ∀ D : Finset E, (∑ e ∈ D, G.c e * G.grad v e ^ 2) ≤ C

variable {G}

theorem BoundedTests.no_flow (h : G.BoundedTests) {o : V} {J : E → ℝ}
    (hu : G.UnitFlow o J) : ¬ G.energy J < ∞ := by
  intro he
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨F,hF⟩ := G.away he (one_div_pos.mpr hc)
  let S := insert o (F.image (fun e ↦ (G.ends e).1) ∪ F.image (fun e ↦ (G.ends e).2))
  obtain ⟨v,A,hv,ha,hb⟩ := h S
  have ho := hv o (mem_insert_self ..)
  have hm : o ∈ A := by
    by_contra h
    exact zero_ne_one ((ha _ h).symm.trans ho)
  let D := G.edgesAt A \ F
  have hd : Disjoint F D := disjoint_sdiff_self_right
  have hp : (∑ e ∈ D, G.grad v e * J e) = 1 := by
    have hz (e : E) (hem : e ∈ G.edgesAt A) (hn : e ∉ D) : G.grad v e * J e = 0 := by
      have hf : e ∈ F := by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨hem,h⟩)
      have h₁ : (G.ends e).1 ∈ S :=
        mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hf))
      have h₂ : (G.ends e).2 ∈ S :=
        mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hf))
      rw [grad,hv _ h₁,hv _ h₂,sub_self,zero_mul]
    rw [sum_subset (show D ⊆ G.edgesAt A from sdiff_subset) hz,G.sum_by_parts v A ha]
    unfold UnitFlow at hu
    simp [hu,mul_ite,hm,ho]
  have hw := G.weighted_cs D (G.grad v) J
  rw [hp,one_pow] at hw
  have hj : 0 ≤ ∑ e ∈ D, J e ^ 2 / G.c e :=
    sum_nonneg fun e _ ↦ div_nonneg (sq_nonneg _) (G.pos e).le
  have hl := (lt_div_iff₀' hc).mp (hF D hd)
  exact hl.not_ge (hw.trans (mul_le_mul_of_nonneg_right (hb D) hj))

end BRW.Merged.Network
