module

public import BRW.SimplifiedDimerRayMeasures

@[expose] public section

/-! Identification of the full public cut measures with the true contracted Kesten ray. The identification is simultaneous for every nonnegative observation score. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d]

attribute [local instance] publicCutSigma

/-- At a single true ray step the two admissible sampling rules retain
the entire public observation and the same root-side set of names. -/
def rayScoreAt (sampleBoundary : Bool) (hd : 2≤d) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) (n : ℕ) : ℝ≥0∞ :=
  let eval := fun e ↦ h (sampledObservation hd Z,rayRootNames Z n,e)
  if sampleBoundary then ((rayBoundary hd Z n).ncard : ℝ≥0∞)⁻¹ * ∑' e : rayBoundary hd Z n, eval e.val
  else eval (namedRayBond Z n)

/-- Count every free edge with at most t root colonies against the chosen sampling rule. -/
def boundedRayMass (bd : Bool) (hd : 2≤d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) :=
  ∑' n : ℕ, if freeRayStep hd Z n ∧ (rayRootKeys Z.1 n).ncard≤t then rayScoreAt bd hd h Z n else 0

/-- On almost every original tree the whole addressed selected measure
and its boundary resampling integrate all public tests against precisely
the true ray and its physical candidate sets. -/
theorem public_cut_masses (p : CriticalOffspring) (hd : 5≤d) (t : ℕ) :
    let hdim : 2≤d := by omega
    ∀ᵐ Z ∂markedInputLaw p hdim, ∀ h : PublicCutData d → ℝ≥0∞,
      selectedCutMass hdim t h Z=boundedRayMass false hdim t h Z ∧ resampledCutMass hdim t h Z=boundedRayMass true hdim t h Z := by
  let hdim : 2≤d := by omega
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let μ := markedInputLaw p hdim
  let _ : IsProbabilityMeasure (seedLaw p hdim) := by unfold seedLaw; infer_instance
  have distinct : ∀ᵐ Z ∂μ, Function.Injective Z.2.1 := Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (names_injective_ae _))
  filter_upwards [distinct,finite_ray_boundary p hd,Measure.quasiMeasurePreserving_fst.ae (Recurrence.spatial_spine_root_sides_finite_ae p d)] with Z names finite side h
  let W := kestenWindow B Z.1
  have reindex (f : List ℕ × ℕ → ℝ≥0∞) : (∑' u, if enabledSlot hdim t u Z then f u else 0)=
      ∑' n, if freeRayStep hdim Z n ∧ (rayRootKeys Z.1 n).ncard≤t then f (raySlot Z.1.1 n) else 0 :=
    windowFreeCut_sum hdim Z t f (fun n ↦ (side n).image _)
  have outcome (n : ℕ) (bound : (rayRootKeys Z.1 n).ncard≤t) (e : Name × Name × Site d × Site d) :
      cutOutcome hdim Q Z (raySlot Z.1.1 n) e=(sampledObservation hdim Z,rayRootNames Z n,e) :=
    congrArg (fun S ↦ (sampledObservation hdim Z,S,e)) (window_root_names_eq Z n t ((side n).image _) bound)
  constructor
  · unfold selectedCutMass; rw [reindex]; apply tsum_congr; intro n
    split
    next yes =>
      exact congrArg h ((congrArg (cutOutcome hdim Q Z (raySlot Z.1.1 n)) (windowBond_ray hdim Z n t yes.1 ((side n).image _) yes.2)).trans (outcome n yes.2 _))
    next => rfl
  · unfold resampledCutMass; rw [reindex]; apply tsum_congr; intro n
    split
    next yes =>
      apply (ray_boundary_average hdim Z n t yes.1.1 names ((side n).image _) yes.2 (finite n t yes.1.1 yes.2)
        (fun e ↦ h (cutOutcome hdim Q Z (raySlot Z.1.1 n) e))).trans
      exact congrArg (_ * ·) (tsum_congr fun e : rayBoundary hdim Z n ↦ congrArg h (outcome n yes.2 e.val))
    next => rfl

/-- Bounded true-ray masses are measurable up to completion, even for arbitrary nonnegative public scores. -/
theorem aemeasurable_boundedRayMass (p : CriticalOffspring) (hd : 5≤d) (t : ℕ) (bd : Bool)
    (h : PublicCutData d → ℝ≥0∞) (mh : Measurable h) :
    let hdim : 2≤d := by omega
    AEMeasurable (boundedRayMass bd hdim t h) (markedInputLaw p hdim) := by
  let hdim : 2≤d := by omega
  have eq := public_cut_masses p hd t
  have meas := cutLaw_integrals p hdim t h mh
  cases bd with
  | false => exact meas.1.aemeasurable.congr (eq.mono fun _ z ↦ (z h).1)
  | true => exact meas.2.1.aemeasurable.congr (eq.mono fun _ z ↦ (z h).2)

/-- Integrating a public score on the two bounded cut measures gives the native infinite-ray sums. -/
theorem public_ray_integrals (p : CriticalOffspring) (hd : 5≤d) (t : ℕ)
    (h : PublicCutData d → ℝ≥0∞) (mh : Measurable h) :
    let hdim : 2≤d := by omega
    (∫⁻ P, h P ∂selectedCutLaw p hdim t)=∫⁻ Z, boundedRayMass false hdim t h Z ∂markedInputLaw p hdim ∧
    (∫⁻ P, h P ∂resampledCutLaw p hdim t)=∫⁻ Z, boundedRayMass true hdim t h Z ∂markedInputLaw p hdim := by
  let hdim : 2≤d := by omega
  have l := (cutLaw_integrals p hdim t h mh).2.2
  have eq := public_cut_masses p hd t
  exact ⟨l.1.trans (lintegral_congr_ae (eq.mono fun _ z ↦ (z h).1)),l.2.trans (lintegral_congr_ae (eq.mono fun _ z ↦ (z h).2))⟩

/-- The whole selected measure is finite at every count cutoff, with total mass at most that cutoff. -/
theorem selectedCutLaw_mass (p : CriticalOffspring) (hd : 2≤d) (t : ℕ) : selectedCutLaw p hd t univ≤t := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  let _ : IsProbabilityMeasure (markedInputLaw p hd) := by unfold markedInputLaw seedLaw; infer_instance
  let h : PublicCutData d → ℝ≥0∞ := fun _ ↦ 1
  have eq (Z : MarkedInput d) : selectedCutMass hd t h Z=freeSlotSum hd Q t (fun _ _ ↦ 1) (kestenView B Z) := by
    unfold selectedCutMass freeSlotSum
    change _=∑' u : List ℕ × ℕ, if windowFreeCut hd Q t (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 Z.2.2 u.1 u.2 then 1 else 0
    rw [kesten_fullRead_sites]; rfl
  have bound := kesten_freeSlotSum_le p hd t (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl)
  have mass := (cutLaw_integrals p hd t h measurable_const).2.2.1
  change (∫⁻ _ : PublicCutData d, (1:ℝ≥0∞) ∂selectedCutLaw p hd t)=_ at mass
  rw [lintegral_const,one_mul] at mass
  rw [mass]
  exact (lintegral_mono_ae (bound.mono fun Z z ↦ (eq Z).symm ▸ z)).trans (by simp)

end BRW.Simplified.Dimer
