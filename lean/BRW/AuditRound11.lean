module

public import BRW.AuditImportProbe
public import BRW.ProofZhuVisitDeficit
import all BRW.AuditRound10
import all BRW.TransienceOfZhu

@[expose] public section

open LatticeProb MeasureTheory BRW BRW.Cut
open scoped Classical ENNReal

#print axioms BRW.Five.singleBond_currentEnergy_le
#print axioms BRW.Five.current_eq_potentialCurrent_of_visits
#print axioms BRW.Five.outsideEstimate_of_visit_bounds
#print axioms BRW.Five.weightedCurrent_draw_of_visits
#print axioms BRW.Five.transience_of_weighted
#print axioms BRW.Five.finitePotentials_of_visit_bounds
#print axioms BRW.Five.outsideEstimate_current_of_visit_bounds
#print axioms BRW.Five.aemeasurable_weightedCurrentEnergy

noncomputable section
namespace Round11

open private tail from BRW.AuditRound10
open private aemeasurable_outsideEnergy from BRW.TransienceOfZhu

-- Use both concrete visit theorems and the very same normalized kernel.
theorem joint (p : CriticalOffspring) :
    ∃ K : Five.CutIntensity, RepresentsCutIntensity p (Five.observationLaw p) K ∧
      RootNormalized (Five.observationLaw p) K ∧
      (∀ᵐ D ∂Five.observationLaw p, Five.FinitePotentials K D ∧
        Five.current K D = Five.potentialCurrent K D) ∧
      Five.OutsideEstimate (Five.observationLaw p) id (Five.current K) ∧
      AEMeasurable (fun D ↦ ∑' e : Five.Candidate D, ENNReal.ofReal
        (Five.weight (Five.project e) * Five.current K D e ^ 2 / Five.conductance D e))
        (Five.observationLaw p) ∧
      (∀ᵐ D ∂Five.observationLaw p, ∀ (b : Five.Bond) (F : Finset (Five.Candidate D)),
        (∀ e ∈ F, Five.project e = b) →
          (∑ e ∈ F, Five.current K D e ^ 2 / Five.conductance D e) ≤ (1 : ℝ) / 8) ∧
      Five.AlmostEveryDraw p (fun _ D ↦ Five.WeightedCurrent D (Five.current K D)) := by
  obtain ⟨K, hDis, hNorm, hReg, _⟩ := exists_spineCurrent_reffree p
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have hCut := cuttingIdentity_visits p
  have hInv := reciprocal_visits_bound p
  have hr := tail p
  have hFin := Five.finitePotentials_of_visit_bounds hCut hDis hr hInv
  have heq := Five.current_eq_potentialCurrent_of_visits hCut hDis hReg hFin
  have hOut := Five.outsideEstimate_of_visit_bounds hCut hDis hReg hNorm hr hInv
  exact ⟨K, hDis, hNorm, hFin.and heq,
    Five.outsideEstimate_current_of_visit_bounds hCut hDis hReg hNorm hr hInv,
    Five.aemeasurable_weightedCurrentEnergy hDis hNorm,
    Five.singleBond_currentEnergy_le hDis hNorm,
    Five.weightedCurrent_draw_of_visits hCut hDis hNorm hReg hFin hOut
      (fun k ↦ aemeasurable_outsideEnergy hDis hNorm (Five.outsideScale k))⟩

-- Type-check the old sequence-based consumer, including its telescope and shell inputs.
theorem regression (p : CriticalOffspring) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  obtain ⟨K, hDis, hNorm, _, _, _, _, hw⟩ := joint p
  exact Five.transience_of_weighted p K hw (Five.telescopeEstimate_proved p K hDis hNorm)
    (Five.shellEstimate_proved p (visitBondDeficit_reffree p))

-- Direct arithmetic on the two-terminal observation from Round 09.
def edge : Five.Candidate Round09.D := ⟨Round09.edge, rfl⟩

theorem one_edge :
    (∑ e ∈ ({edge} : Finset (Five.Candidate Round09.D)),
      (-1 : ℝ) ^ 2 / Five.conductance Round09.D e) = 1 / 8 := by
  rw [Finset.sum_singleton]
  change (-1 : ℝ) ^ 2 / (Round09.D.conductance Round09.edge : ℝ) = 1 / 8
  rw [Round09.conductance]
  norm_num

-- All m edges project to the same bond, use 2m terminals, and carry unit current.
theorem saturated (m : ℕ) (hm : 0 < m) :
    (∑ _e ∈ Finset.range m, (1 : ℝ) ^ 2 / (4 * (2 * (m : ℝ)))) = 1 / 8 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h : (m : ℝ) ≠ 0 := by positivity
  field_simp
  norm_num

#check Round11.joint
#check Round11.regression
#check Round11.one_edge
#check Round11.saturated
#print axioms Round11.joint
#print axioms Round11.regression
#print axioms Round11.one_edge
#print axioms Round11.saturated

end Round11
