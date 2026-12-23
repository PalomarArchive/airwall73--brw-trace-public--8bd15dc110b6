module

public import BRW.MergedTraceEnergy
public import BRW.SimplifiedRouteExpansion
import all BRW.ProofShellEstimate
import all BRW.ProofTelescopeEstimate

@[expose] public section

/-! Dec23 §6 before the displacement. The directly projected signed
current is a unit flow. This statement does not give a bound on its
expected energy. -/

noncomputable section
open LatticeProb MeasureTheory Finset
open scoped ENNReal Classical

namespace BRW.Merged
open Simplified Cut Five
open private forward_ends bondEnds_forward from BRW.ProofShellEstimate
open BRW.Five (observedBond)
open private measurableSet_observedBond_code from BRW.ProofTelescopeEstimate

/-- (6.1) for an arbitrary finite family, in particular for an entire
fibre. The canonical orientation of the candidates is used. -/
theorem direct_cs (D : Observations 5) (hg : CandidateGeometry D)
    (J : Candidate D → ℝ) (F : Finset (Candidate D)) :
    (∑ e ∈ F, J e) ^ 2 ≤ (∑ e ∈ F, conductance D e) *
      ∑ e ∈ F, (J e)^2 / conductance D e := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (fun e _ ↦ (hg e).1.le)
    (fun e _ ↦ div_nonneg (sq_nonneg _) (hg e).1.le)
  intro e _
  rw [mul_div_cancel₀ _ (hg e).1.ne']

private theorem unshifted (D : Observations 5) (a v x : Site 5) (i : Fin 5)
    (ha : (lattice 5).Adj a v) :
    displacedStep D 0 a v x i = stepSign s(x,x+unit i) a v := by
  have hzero (y : Site 5) : shiftedSite D 0 y = y := by
    ext j
    simp [shiftedSite]
  rw [displacedStep_eq_signed_route,routeValue,hzero,hzero]
  by_cases h : s(a,v) = s(x,x+unit i)
  · rw [h,forward_ends]
    have hg : routedCrossing x (x+unit i) x i = 1 := by
      have hk : ∀ j < i, x j = (x+unit i) j := by
        intro j hj
        simp [unit,Pi.single_eq_of_ne hj.ne]
      rw [routedCrossing,ite_eq_left (And.intro hk (fun _ _ ↦ rfl))]
      simp [unit]
    rw [show routedCrossing (x,x+unit i).1 (x,x+unit i).2 x i = 1 from hg,mul_one]
  · have hs : stepSign s(x,x+unit i) a v = 0 := by simp [stepSign,bondFlag,h]
    have hb : (lattice 5).Adj (bondEnds s(a,v)).1 (bondEnds s(a,v)).2 := by
      rcases Sym2.eq_iff.mp (bondEnds_mk s(a,v)) with h|h <;> rw [h.1,h.2]
      · exact ha
      · exact ha.symm
    obtain ⟨j,hj⟩ := bondEnds_forward hb
    rw [hs,hj]
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨hx,hi⟩ := routedCrossing_single_step hn
    exact h (by rw [hx,hi,← hj,bondEnds_mk])

theorem raw_projection (ω : SpatialSample 5)
    (hω : ∀ v : Site 5, {w | w ∈ kestenTree ω.1 ∧ position 0 ω.2 w = v}.Finite)
    (D : Observations 5) (x : Site 5) (i : Fin 5) :
    signedBondCount s(x,x+unit i) ω = displacedSpineFlow ω D 0 x i := by
  let b := s(x,x+unit i)
  let Q : Finset (Site 5) := {(bondEnds b).1,(bondEnds b).2}
  let Y := spatialSpine 0 ω
  rw [signedBondCount_eq_sum ω hω Q b (by simp [Q]), displacedSpineFlow]
  symm
  simp_rw [fun n ↦ unshifted D _ _ x i (spineStep_present ω n).1]
  apply tsum_eq_sum
  intro n hn
  have h : s(Y n,Y (n+1)) ≠ b := by
    intro he
    apply hn
    apply (spineTimes_finite ω hω Q).mem_toFinset.mpr
    change Y n ∈ Q
    rcases Sym2.eq_iff.mp (he.trans (bondEnds_mk b).symm) with hh|hh <;>
      simp [Q,hh.1]
  change stepSign b (Y n) (Y (n+1)) = 0
  simp [stepSign,bondFlag,h]

def projected (K : CutIntensity) (D : Observations 5) : LatticeCurrent :=
  fun x i ↦ ∑' e : Candidate D, if project e = s(x,x+unit i) then current K D e else 0

def originalMean (p : CriticalOffspring) (t : ShiftSample) : LatticeCurrent :=
  fun x i ↦ (shiftExperiment p)[fun q ↦ signedBondCount s(x,x+unit i) q.1.1 |
    shiftObservationSpace] t

private theorem integrable_raw (p : CriticalOffspring) (x : Site 5) (i : Fin 5) :
    Integrable (fun t : ShiftSample ↦ signedBondCount s(x,x+unit i) t.1.1) (shiftExperiment p) := by
  let b := s(x,x+unit i)
  apply (shiftExperiment_tree p).integrable_comp_of_integrable (g := signedBondCount b)
  exact (integrable_toReal_of_lintegral_ne_top (measurable_bondCount b true).aemeasurable
    (bondCount_mean_lt_top p b true).ne).sub (integrable_toReal_of_lintegral_ne_top
      (measurable_bondCount b false).aemeasurable (bondCount_mean_lt_top p b false).ne)

theorem original_div (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    ∀ x, latticeDivergence (originalMean p t) x = if x = 0 then 1 else 0 := by
  let μ := shiftExperiment p
  have hm : shiftObservationSpace ≤ (inferInstance : MeasurableSpace ShiftSample) :=
    measurable_shiftObservation.comap_le
  apply ae_all_iff.mpr
  intro x
  let c : ℝ := if x=0 then 1 else 0
  let f (i : Fin 5) (t : ShiftSample) := signedBondCount s(x,x+unit i) t.1.1
  let g (i : Fin 5) (t : ShiftSample) := signedBondCount s(x-unit i,x-unit i+unit i) t.1.1
  have hf (i) : Integrable (f i) μ := integrable_raw p x i
  have hg (i) : Integrable (g i) μ := integrable_raw p (x-unit i) i
  have hpath : (∑ i, (f i - g i)) =ᵐ[μ] (fun _ ↦ c) := by
    filter_upwards [(shiftExperiment_tree p).quasiMeasurePreserving.ae
      ((finite_particles_at_all_sites p (by decide) (0 : Site 5)).and
        (displacedSpineFlow_unit p))] with t ht
    simp only [Finset.sum_apply,Pi.sub_apply,f,g,raw_projection t.1.1 ht.1 (shiftObservation t)]
    exact ht.2 (shiftObservation t) 0 (fun _ ↦ ⟨le_rfl,zero_lt_one⟩) x
  have he := condExp_congr_ae (m := shiftObservationSpace) hpath
  rw [condExp_const hm c] at he
  have hsum := condExp_finsetSum (s := (univ : Finset (Fin 5)))
    (fun i _ ↦ (hf i).sub (hg i)) shiftObservationSpace
  have hcoords := ae_all_iff.mpr (fun i ↦ condExp_sub (hf i) (hg i) shiftObservationSpace)
  filter_upwards [he, hsum, hcoords] with t hc hsum' hdiff
  calc
    _ = ∑ i, μ[f i - g i | shiftObservationSpace] t := sum_congr rfl fun i _ ↦ (hdiff i).symm
    _ = _ := by simpa only [Finset.sum_apply] using hsum'.symm.trans hc

theorem original_support (p : CriticalOffspring) : ∀ᵐ t ∂shiftExperiment p,
    supported t.1.1 (originalMean p t) := by
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro i
  let A := {t : ShiftSample | ¬observedBond (shiftObservation t) x (x+unit i)}
  have hA : MeasurableSet[shiftObservationSpace] A :=
    ⟨{D | ¬observedBond D x (x+unit i)},(measurableSet_observedBond_code x (x+unit i)).compl,rfl⟩
  let f (t : ShiftSample) := signedBondCount s(x,x+unit i) t.1.1
  have hz : A.indicator f =ᵐ[shiftExperiment p] 0 := by
    filter_upwards with t
    by_cases h : t ∈ A
    · rw [Set.indicator_of_mem h]
      have hn := (shiftObservation_bond t x (x+unit i)).not.mp h
      have hne (n : ℕ) :
          s(spatialSpine 0 t.1.1 n,spatialSpine 0 t.1.1 (n+1)) ≠ s(x,x+unit i) := by
        intro he
        have hh := spineStep_present t.1.1 n
        apply hn
        rcases Sym2.eq_iff.mp he with a|a <;> rw [a.1,a.2] at hh
        · exact hh
        · exact hh.symm
      simp only [f,signedBondCount,bondCount,bondFlag,hne,false_and,ite_false]
      simp
    · simp [h]
  have hc := (condExp_indicator (integrable_raw p x i) hA).symm.trans (condExp_congr_ae hz)
  rw [condExp_zero] at hc
  filter_upwards [hc] with t h ht
  rw [Set.indicator_of_mem ((shiftObservation_bond t x (x+unit i)).not.mpr ht : t ∈ A)] at h
  exact h

theorem projected_unit (p : CriticalOffspring) {K : CutIntensity}
    (hK : RepresentsCutIntensity p (observationLaw p) K) (hn : RootNormalized (observationLaw p) K) :
    ∀ᵐ t ∂shiftExperiment p,
      (traceNet t.1.1).UnitFlow (traceRoot 0 t.1.1)
        (restrictFlow t.1.1 (projected K (shiftObservation t))) := by
  filter_upwards [projected_bond_current p hK hn,original_div p,original_support p] with t he hd hs
  have eq : projected K (shiftObservation t) = originalMean p t := by
    funext x i
    obtain ⟨F,hF,h⟩ := he s(x,x+unit i)
    rw [originalMean,h,projected,tsum_eq_sum (s := F) (fun e hm ↦ ite_eq_right (mt (hF e).mpr hm))]
    exact sum_congr rfl fun e h ↦ ite_eq_left ((hF e).mp h)
  rw [eq]
  exact restrict_unit t.1.1 _ hs hd

end BRW.Merged
