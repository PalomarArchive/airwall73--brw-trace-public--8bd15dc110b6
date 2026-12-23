module

public import BRW.MergedAnnulusLayer

@[expose] public section

/-! Exact translation and symmetric difference estimates for (3.4). -/

noncomputable section
open LatticeProb Finset Filter
open scoped Classical Topology

namespace BRW.Merged.Boundary
open Simplified
variable {d R k : ℕ} {x z : Site d}

theorem layers (hx : dist 0 x ≤ k) (hk : 2*k ≤ R) :
    changed x R ⊆ layer d R k ∪ layer d (2*R) k := by
  intro v hv
  have h₁ : dist 0 (v+x) ≤ dist 0 v + k := by
    refine (dist_triangle 0 v (v+x)).trans (add_le_add le_rfl ?_)
    simpa using hx
  have h₂ : dist 0 v ≤ dist 0 (v+x) + k := by
    refine (dist_triangle 0 (v+x) v).trans (add_le_add le_rfl ?_)
    rw [dist_comm]
    simpa using hx
  simp only [changed,Finset.mem_union,Finset.mem_sdiff,mem_shifted,mem_annulus] at hv
  rw [Finset.mem_union,mem_layer (by omega : k ≤ R),mem_layer (by omega : k ≤ 2*R)]
  push_cast
  rcases hv with ⟨⟨h,h'⟩,hn⟩|⟨⟨h,h'⟩,hn⟩
  · by_cases hu : dist 0 v ≤ R
    · left; constructor <;> linarith
    right
    have h₃ := lt_of_not_ge fun hr ↦ hn ⟨lt_of_not_ge hu,hr⟩
    constructor <;> linarith
  · by_cases hu : dist 0 (v+x) ≤ R
    · left; constructor <;> linarith
    right
    have h₃ := lt_of_not_ge fun hr ↦ hn ⟨lt_of_not_ge hu,hr⟩
    constructor <;> linarith

theorem far (hx : dist 0 x ≤ k) (hk : 2*k ≤ R) (hz : z ∈ changed x R) :
    (R:ℝ)/2 < dist 0 z ∧ dist 0 z ≤ 3*R := by
  have hv := layers hx hk hz
  have he : 2*(k:ℝ) ≤ R := by exact_mod_cast hk
  rw [Finset.mem_union,mem_layer (by omega : k ≤ R),mem_layer (by omega : k ≤ 2*R)] at hv
  push_cast at hv
  rcases hv with ⟨h,h'⟩|⟨h,h'⟩ <;> constructor <;> linarith

theorem translation (x : Site d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ((changed x R).card : ℝ) ≤ C * (R:ℝ)^(d-1) ∧
      ∀ z ∈ changed x R, (R:ℝ)/2 < dist 0 z ∧ dist 0 z ≤ 3*R := by
  obtain ⟨k,hk⟩ := exists_nat_ge (dist 0 x)
  refine ⟨1+2*(4*k*d)*7^(d-1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*k+1)] with R hr
  have h : 2*k ≤ R := by omega
  refine ⟨?_,fun z hz ↦ far hk h hz⟩
  have hc := (card_le_card (layers hk h)).trans (card_union_le _ _)
  apply le_trans (Nat.cast_le.mpr hc)
  rw [Nat.cast_add]
  refine (add_le_add (layer_card d (R := R) (by omega) (by omega) (by omega) (by omega))
    (layer_card d (R := R) (by omega) (by omega) (by omega) (by omega))).trans ?_
  rw [mul_pow,add_mul]
  nlinarith only [show 0 ≤ (R:ℝ)^(d-1) by positivity]

end BRW.Merged.Boundary
