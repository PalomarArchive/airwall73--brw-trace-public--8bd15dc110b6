module

public import BRW.MergedCurrent

@[expose] public section

/-! The absolutely convergent pairing from §2.1. Finite-energy
currents have a well-defined pairing even on an infinite network. -/

noncomputable section
open Finset Filter
open scoped Classical ENNReal Topology

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

def Pairable (J K : E → ℝ) := Summable (fun e ↦ |J e * K e / G.c e|)

def inner (J K : E → ℝ) := ∑' e, J e * K e / G.c e

theorem energy_sum {J : E → ℝ} (hJ : G.energy J < ∞) :
    HasSum (fun e ↦ J e ^ 2 / G.c e) (G.energy J).toReal := by
  have hs := ENNReal.summable_toReal (f := fun e ↦ ENNReal.ofReal (J e^2 / G.c e)) hJ.ne
  unfold energy
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa only [fun e ↦ ENNReal.toReal_ofReal (div_nonneg (sq_nonneg (J e)) (G.pos e).le)] using hs.hasSum

theorem energy_inner {J : E → ℝ} (hJ : G.energy J < ∞) :
    G.inner J J = (G.energy J).toReal := by
  simpa only [inner,pow_two] using (G.energy_sum hJ).tsum_eq

theorem finite_pair {J K : E → ℝ} (hJ : G.energy J < ∞) (hK : G.energy K < ∞) :
    G.Pairable J K := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
    ((G.energy_sum hJ).summable.add (G.energy_sum hK).summable)
  intro e
  rw [abs_div,abs_of_pos (G.pos _),← add_div]
  apply div_le_div_of_nonneg_right _ (G.pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (J e + K e),sq_nonneg (J e - K e)]

theorem inner_sq_le {J K : E → ℝ} (hJ : G.energy J < ∞) (hK : G.energy K < ∞) :
    G.inner J K ^ 2 ≤ (G.energy J).toReal * (G.energy K).toReal := by
  have hp : Summable (fun e ↦ J e * K e / G.c e) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using (show Summable _ from G.finite_pair hJ hK)
  refine le_of_tendsto_of_tendsto' (hp.hasSum.pow 2)
    (Tendsto.mul (G.energy_sum hJ) (G.energy_sum hK)) fun S ↦ ?_
  have hp₁ (e : E) : J e / G.c e * K e = J e * K e / G.c e := div_mul_eq_mul_div ..
  have hp₂ (e : E) : G.c e * (J e / G.c e)^2 = J e^2 / G.c e := by
    have := G.pos e
    field_simp
  simpa only [hp₁,hp₂] using G.weighted_cs S (fun e ↦ J e / G.c e) K

theorem supported_pair {J : E → ℝ} {S : Finset E} (h : ∀ e ∉ S, J e = 0) (K : E → ℝ) :
    G.Pairable J K ∧ G.Pairable K J := by
  constructor <;> exact summable_of_ne_finset_zero (s := S) (fun e he ↦ by simp [h e he])

end BRW.Merged.Network
