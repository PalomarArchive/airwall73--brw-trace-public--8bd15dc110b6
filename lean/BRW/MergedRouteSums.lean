module

public import BRW.SimplifiedShiftProjection
import all BRW.ProofShellEstimate

@[expose] public section

/-! §6.3 on the actual experiment. The two columns and the projected
current have a common finite support for every output bond. The final
estimate sums the second factor over the entire lattice. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped Classical ENNReal

namespace BRW.Merged
open Simplified Five Cut
open private projected_present from BRW.ProofShellEstimate

variable [shiftPower : ShiftExponent]

def column (D : Observations 5) (z : Site 5) (i : Fin 5) : ℝ :=
  ∑' e : Candidate D, conductance D e * (routeUse D (project e) z i).toReal

def routedCost (D : Observations 5) (J : Candidate D → ℝ) (z : Site 5) (i : Fin 5) : ℝ :=
  ∑' e, (routeUse D (project e) z i).toReal * (J e)^2 / conductance D e

/-- The finite support does not depend on a current, or on a particular vector. -/
theorem route_support (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p, ∀ z i,
    ∃ F : Finset (Candidate (shiftObservation t)), ∀ e ∉ F,
      routeUse (shiftObservation t) (project e) z i = 0 ∧
        meanRoutedCrossing (shiftObservation t) (project e) z i = 0 := by
  filter_upwards [shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
    (routedCandidates_finite p)] with t ht hf
  obtain ⟨u,_,_,hu⟩ := ht
  rw [hu]
  intro z i
  refine ⟨(hf u z i).toFinset, fun e he ↦ ?_⟩
  rw [Set.Finite.mem_toFinset] at he
  exact ⟨not_ne_iff.mp fun h ↦ he (exists_shift_of_use _ _ _ _ h),
    not_ne_iff.mp fun h ↦ he (exists_shift_of_mean_ne_zero _ h)⟩

/-- (6.4) as a sum of the entire column at every output. -/
theorem column_bound (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p, ∀ z i,
    let D := shiftObservation t
    let s := shiftScale D z
    column D z i ≤ 320 * (5^5 * (32/s)^5) *
      ∑ w ∈ latticeCube z (5*s), ((particleLocalTime 0 t.1.1 w).toReal)^2 := by
  filter_upwards [route_support p,shiftExperiment_column p] with t hf hb z i
  obtain ⟨F,hF⟩ := hf z i
  dsimp only
  rw [column,tsum_eq_sum (s := F) (fun e he ↦ by simp [(hF e he).1])]
  exact hb z i F

/-- (6.5) for the same conditional current as in the shell estimate. -/
theorem displaced_bound (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ t ∂shiftExperiment p, ∀ z i, conditionalSpineFlow p t z i ^ 2 ≤
      column (shiftObservation t) z i *
        routedCost (shiftObservation t) (current K (shiftObservation t)) z i := by
  filter_upwards [route_support p,conditionalSpineFlow_eq_displacedCurrent p hK hn,
    shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
      (finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5))] with t hf he ht hb z i
  have hg : CandidateGeometry (shiftObservation t) := by
    obtain ⟨u,_,_,hu⟩ := ht
    rw [hu]
    exact observeDraw_candidateGeometry (root_mem_ordinaryTree _) hb u.1 u.2
  obtain ⟨F,hF⟩ := hf z i
  rw [he,displacedCurrent,column,routedCost,tsum_eq_sum (s := F) (fun e he ↦ by simp [(hF e he).2]),
    tsum_eq_sum (s := F) (fun e he ↦ by simp [(hF e he).1]),
    tsum_eq_sum (s := F) (fun e he ↦ by simp [(hF e he).1])]
  exact routedCurrent_cauchy _ hg _ _ _ F

/-- Six times the incoming energy controls the total cost, also for
currents of infinite energy. -/
theorem total_routed_cost (D : Observations 5) (J : Candidate D → ℝ)
    (hg : CandidateGeometry D) (ha : ∀ e : Candidate D, (lattice 5).Adj (bondEnds (project e)).1 (bondEnds (project e)).2) :
    (∑ i, ∑' z, ENNReal.ofReal (routedCost D J z i)) ≤
      6 * ∑' e, ENNReal.ofReal (J e ^ 2 / conductance D e) := by
  let U e := ENNReal.ofReal (J e ^ 2 / conductance D e)
  have hb (z : Site 5) (i : Fin 5) : ENNReal.ofReal (routedCost D J z i) ≤
      ∑' e, routeUse D (project e) z i * U e := by
    by_cases hs : Summable (fun e ↦ (routeUse D (project e) z i).toReal * (J e)^2 / conductance D e)
    · rw [routedCost,ENNReal.ofReal_tsum_of_nonneg (fun e ↦ div_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (hg e).1.le) hs]
      refine le_of_eq (tsum_congr fun e ↦ ?_)
      have hn : routeUse D (project e) z i ≠ ⊤ := measure_ne_top shiftLaw _
      rw [mul_div_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hn]
    · simp [routedCost,tsum_eq_zero_of_not_summable hs]
  calc
    _ ≤ ∑ i, ∑' z, ∑' e, routeUse D (project e) z i * U e :=
      sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun z ↦ hb z i
    _ = ∑' e, (∑ i, ∑' z, routeUse D (project e) z i) * U e := by
      conv_lhs =>
        arg 2
        ext i
        rw [ENNReal.tsum_comm]
      rw [← Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      simp only [sum_mul,ENNReal.tsum_mul_right]
    _ ≤ ∑' e, 6 * U e := ENNReal.tsum_le_tsum fun e ↦
      mul_le_mul_left (routeUse_row _ _ (ha e)) _
    _ = _ := by rw [ENNReal.tsum_mul_left]

theorem total_routed_cost_ae (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    ∀ J : Candidate (shiftObservation t) → ℝ,
      (∑ i, ∑' z, ENNReal.ofReal (routedCost (shiftObservation t) J z i)) ≤
        6 * ∑' e, ENNReal.ofReal (J e ^ 2 / conductance (shiftObservation t) e) := by
  filter_upwards [shiftObservation_good_draw p,(shiftExperiment_tree p).quasiMeasurePreserving.ae
    (finite_bondTerminals_ae p (by decide : 4 < 5) (0 : Site 5))] with t ht hf
  obtain ⟨u,_,_,hu⟩ := ht
  rw [hu]
  exact fun J ↦ total_routed_cost _ J
    (observeDraw_candidateGeometry (root_mem_ordinaryTree _) hf u.1 u.2)
    fun e ↦ (projected_present t.1.1 u ⟨e,rfl⟩).1

end BRW.Merged
