module

public import BRW.MergedTraceEnergy
public import BRW.MergedShell

@[expose] public section

/-! Theorem 1.2. The witness is measurable on the observation space.
Its zero extension on the lattice and the flow on the realised trace
have exactly the same energy. Resistance uses the infimum over all
unit flows in the paper. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified

theorem balanced_bound {R : ℝ} (hR : 2 ≤ R) :
    balance R ≤ 6*R^(-(1:ℝ)/4)*(Real.log R)^2 := by
  let q := R^(-(1:ℝ)/4)
  have hp : 0 < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hl : 1/2 ≤ Real.log R := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    have h' := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hR
    norm_num at h
    linarith
  have hm : shellShiftScale R ≤ 2*R^((3:ℝ)/4) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ R^((3:ℝ)/4))
    change (⌈R^((3:ℝ)/4)⌉₊ : ℝ) ≤ _
    linarith [Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 3/4)]
  have he : q*R = R^((3:ℝ)/4) := by
    rw [show q*R = R^(-(1:ℝ)/4)*R^(1:ℝ) by simp [q],← Real.rpow_add hp]; norm_num
  have hf : shellShiftScale R/R ≤ 2*q := by
    rw [div_le_iff₀ hp,mul_assoc,he]
    exact hm
  have hb : q ≤ 4*q*(Real.log R)^2 := by
    have hs : 1 ≤ 4*(Real.log R)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hs hq.le]
  calc
    _ = R^2/(shellShiftScale R)^3 + (shellShiftScale R/R)*(Real.log R)^2 := by
      unfold balance
      ring
    _ ≤ 4*q*(Real.log R)^2 + (2*q)*(Real.log R)^2 :=
      add_le_add ((largeScale_rate hR).trans hb) (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
    _ = _ := by dsimp [q]; ring

theorem finite_mean_energy (p : CriticalOffspring) :
    (∫⁻ t, latticeFlowEnergy (conditionalSpineFlow p t) ∂shiftExperiment p) < ⊤ := by
  obtain ⟨C,hC,h⟩ := energy_in_shell p (3/4) (by norm_num) (by norm_num)
  apply mean_energy_of_shell p (6*C)
  intro k hk
  let R := (2:ℝ)^k
  have hr : 2 ≤ R := by
    simpa [R] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  refine (h R hr).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C*(6*R^(-(1:ℝ)/4)*(Real.log R)^2) := mul_le_mul_of_nonneg_left (balanced_bound hr) hC.le
    _ = _ := by dsimp [R]; ring

def IsRandomUnit (p : CriticalOffspring) (θ : ShiftSample → LatticeCurrent) : Prop :=
  Measurable[shiftObservationSpace] θ ∧
  ∀ᵐ t ∂shiftExperiment p, supported t.1.1 (θ t) ∧
    (traceNet t.1.1).UnitFlow (traceRoot 0 t.1.1) (restrictFlow t.1.1 (θ t)) ∧
    (traceNet t.1.1).energy (restrictFlow t.1.1 (θ t)) = latticeFlowEnergy (θ t)

theorem flow_is_unit (p : CriticalOffspring) : IsRandomUnit p (conditionalSpineFlow p) := by
  constructor
  · have hm (x : Site 5) (i : Fin 5) :
        Measurable[shiftObservationSpace] (fun t ↦ conditionalSpineFlow p t x i) :=
      (stronglyMeasurable_condExp (m := shiftObservationSpace) (μ := shiftExperiment p)
        (f := fun t ↦ sampledCrossings t x i)).measurable
    let : MeasurableSpace ShiftSample := shiftObservationSpace
    exact .of_eval fun x ↦ .of_eval (hm x)
  filter_upwards [conditionalSpineFlow_unit p,conditionalSpineFlow_zero_of_missing p] with t hu hs
  exact ⟨hs,restrict_unit _ _ hs hu,restrict_energy _ _ hs⟩

theorem resistance_comparison (p : CriticalOffspring) (θ : ShiftSample → LatticeCurrent)
    (hθ : IsRandomUnit p θ) :
    (∫⁻ ω, traceInfResistance ω ∂spatialLaw p 5) ≤
      ∫⁻ t, latticeFlowEnergy (θ t) ∂shiftExperiment p := by
  rw [← (shiftExperiment_tree p).lintegral_comp measurable_traceInfResistance]
  apply lintegral_mono_ae
  filter_upwards [hθ.2] with t h
  exact iInf_le_of_le (restrictFlow t.1.1 (θ t)) (iInf_le_of_le h.2.1 h.2.2.le)

theorem random_flow (p : CriticalOffspring) :
    MeasurePreserving (fun t : ShiftSample ↦ t.1.1) (shiftExperiment p) (spatialLaw p 5) ∧
    ∃ θ : ShiftSample → LatticeCurrent, IsRandomUnit p θ ∧
      (∫⁻ ω, traceInfResistance ω ∂spatialLaw p 5) ≤
        (∫⁻ t, (traceNet t.1.1).energy (restrictFlow t.1.1 (θ t)) ∂shiftExperiment p) ∧
      (∫⁻ t, (traceNet t.1.1).energy (restrictFlow t.1.1 (θ t)) ∂shiftExperiment p) < ⊤ := by
  have hu := flow_is_unit p
  refine ⟨shiftExperiment_tree p,conditionalSpineFlow p,hu,?_⟩
  have he := lintegral_congr_ae (hu.2.mono fun t h ↦ h.2.2)
  rw [he]
  exact ⟨resistance_comparison p _ hu,finite_mean_energy p⟩

theorem mean_resistance (p : CriticalOffspring) :
    (∫⁻ ω, traceInfResistance ω ∂spatialLaw p 5) < ⊤ := by
  obtain ⟨_,_,h,h'⟩ := (random_flow p).2
  exact h.trans_lt h'

theorem transience (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, firstReturn ω < 1 := by
  filter_upwards [ae_lt_top measurable_traceInfResistance (mean_resistance p).ne] with ω h
  apply (firstReturn_lt_iff ω).mpr
  by_contra he
  apply h.ne
  exact top_unique (le_iInf fun K ↦ le_iInf fun hu ↦ le_of_not_gt (fun ht ↦ he ⟨K,hu,ht⟩))

end BRW.Merged
