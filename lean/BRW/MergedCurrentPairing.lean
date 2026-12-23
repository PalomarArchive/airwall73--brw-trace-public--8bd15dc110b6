module

public import BRW.MergedPairing
public import BRW.MergedFiniteCapacity

@[expose] public section

/-! The pairing identities for the killed potential in Lemma 2.1
and for overlapping cuts in Lemma 5.1. -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace BRW.Merged.Network
variable {V E : Type*} (G : Network V E)

theorem current_inner (J : E → ℝ) (v : V → ℝ) {S : Finset V} (hv : ∀ x ∉ S, v x = 0) :
    G.Pairable J (G.current v) ∧
    G.inner J (G.current v) = ∑ x ∈ S, v x * G.div J x := by
  have hz : ∀ e ∉ G.edgesAt S, G.current v e = 0 := by
    intro e he
    rw [current,G.grad_zero v hv he,mul_zero]
  refine ⟨(G.supported_pair hz J).2,?_⟩
  rw [inner,tsum_eq_sum (s := G.edgesAt S) (fun e he ↦ by simp [hz e he]),
    ← G.sum_by_parts v S hv J]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [current]
  have := G.pos e
  field_simp

theorem killed_inner [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (h : G.Active) {S : Finset V} {o : V} (ho : o ∈ S)
    {J : E → ℝ} (hu : G.UnitFlow o J) :
    G.Pairable J (G.current (G.killed h S o)) ∧ G.inner J (G.current (G.killed h S o)) = 1 := by
  obtain ⟨hs,he⟩ := G.current_inner J _ (G.killed_zero h ho)
  refine ⟨hs,he.trans ?_⟩
  unfold UnitFlow at hu
  simp [hu,mul_ite,ho]

theorem combination_inner (S : Finset (Finset V)) (a : Finset V → ℝ) (J : E → ℝ) :
    G.Pairable (G.combination S a) J ∧
    G.inner (G.combination S a) J = ∑ A ∈ S, a A / G.kappa A * G.flux A J :=
  ⟨(G.supported_pair (G.combination_zero S a) J).1,G.pairing S a J⟩

theorem segment_sq (o : V) (S : Finset (Finset V)) (a : Finset V → ℝ)
    (ho : ∀ A ∈ S, o ∈ A) (ha : ∀ A ∈ S, 0 ≤ a A)
    (hflux : ∀ A ∈ S, G.flux A (G.combination S a) ≤ 1)
    {J : E → ℝ} (hu : G.UnitFlow o J) (hf : G.energy J < ∞) :
    let T := ∑ A ∈ S, a A / G.kappa A
    G.inner (G.combination S a) J = T ∧
    T ^ 2 ≤ (G.energy (G.combination S a)).toReal * (G.energy J).toReal ∧
    (G.energy (G.combination S a)).toReal * (G.energy J).toReal ≤ T * (G.energy J).toReal := by
  intro T
  have he : G.inner (G.combination S a) J = T := by
    rw [(G.combination_inner S a J).2]
    exact sum_congr rfl fun A hA ↦ by
      rw [(G.unitFlow_iff_flux o J).mp hu,ite_eq_left (ho A hA),mul_one]
  have h₀ : 0 ≤ T := sum_nonneg fun A hA ↦ div_nonneg (ha A hA) (G.kappa_nonneg A)
  have hj : G.energy (G.combination S a) ≤ ENNReal.ofReal T :=
    (G.energy_eq _ _ (G.combination_zero S a)).trans_le
      (ENNReal.ofReal_le_ofReal (G.energy_combination S a ha hflux))
  refine ⟨he,?_,mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg⟩
  · rw [← he]
    exact G.inner_sq_le (hj.trans_lt ENNReal.ofReal_lt_top) hf
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hj).trans_eq (ENNReal.toReal_ofReal h₀)

end BRW.Merged.Network
