module

public import BRW.SimplifiedContacts
import all BRW.ProofContactsGrowLinearly

@[expose] public section

/-! The two sums in §8.2. Group a' ≥ 1 and j' ≥ 0 by their sum
m and count the m possible representations, including m = 1. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Contact
open BRW (inverseLinear)
open private tsum_telescoping_le inverseLinear_sum_le from BRW.ProofContactsGrowLinearly

def index : ℕ × ℕ ≃ Σ m : ℕ, Fin (m+1) where
  toFun q := ⟨q.1+q.2,⟨q.1,by omega⟩⟩
  invFun s := (s.2.val,s.1-s.2.val)
  left_inv := by rintro ⟨b,k⟩; simp
  right_inv := by
    rintro ⟨m,⟨b,hb⟩⟩
    refine Sigma.ext (show b + (m-b) = m by omega) ?_
    exact (Fin.heq_ext_iff (show b+(m-b)+1 = m+1 by omega)).mpr rfl

theorem group_by_sum (f : ℕ → ℝ≥0∞) :
    (∑' b : ℕ, ∑' k : ℕ, f (b+1+k)) = ∑' m : ℕ, (m:ℝ≥0∞) * f m := by
  have he := index.tsum_eq (fun s ↦ f (s.1+1))
  rw [ENNReal.tsum_prod',ENNReal.tsum_sigma'] at he
  rw [tsum_eq_zero_add' (f := fun m : ℕ ↦ (m:ℝ≥0∞) * f m) ENNReal.summable]
  simpa [index,Nat.add_right_comm,tsum_fintype,nsmul_eq_mul] using he

theorem reciprocal_cubic {u : ℝ} (hu : 1 ≤ u) :
    (∑' m : ℕ, ENNReal.ofReal (m / (u + m)^3)) ≤ ENNReal.ofReal (1/u) := by
  let F (m : ℕ) := 1 / (u + m)
  have hu' : 0 < u := by linarith
  have hm (m : ℕ) : F (m+1) ≤ F m := by
    unfold F
    gcongr
    omega
  rw [tsum_eq_zero_add' ENNReal.summable,Nat.cast_zero,zero_div,ENNReal.ofReal_zero,zero_add]
  refine le_trans ?_ ((tsum_telescoping_le F (fun _ ↦ by unfold F; positivity) hm).trans_eq
    (by simp [F]))
  refine ENNReal.tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_
  unfold F
  push_cast
  have hpos : 0 < u+m := by positivity
  have hpos' : 0 < u+(m+1) := by positivity
  calc
    _ ≤ (u+(m+1))/(u+(m+1))^3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith

theorem finite_sum (n L : ℕ) :
    (∑' a : Fin (n+1), ∑' j : Fin (L+1), (((a.val+j.val : ℕ) : ℝ≥0∞)+1)⁻¹) ≤
      ((n+L+1 : ℕ) : ℝ≥0∞) :=
  inverseLinear_sum_le n L

end BRW.Merged.Contact
