module

public import BRW.SimplifiedDimerCutMeasures
public import BRW.SimplifiedDimerRayIntegral

@[expose] public section

/-! Selected and uniformly resampled measures on the full public observation of the true contracted ray, restricted by root-side size. -/

noncomputable section
open LatticeProb MeasureTheory Finset Set
open scoped Classical ENNReal
namespace BRW.Simplified.Dimer
open Local
variable {d : ℕ} [NeZero d] {hd : 2≤d}

attribute [local instance] publicCutSigma

/-- Test the actual addressed free cut in the Kesten sample with root-side cutoff t. -/
def enabledSlot (hd : 2≤d) (t : ℕ) (u : List ℕ × ℕ) (Z : MarkedInput d) :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  windowFreeCut hd Q t (kestenWindow (cutWindow Q) Z.1) Z.2.2 u.1 u.2

/-- Measurability of eligibility for a specified addressed slot. -/
theorem measurable_enabledSlot (hd : 2≤d) (t : ℕ) (u : List ℕ × ℕ) : MeasurableSet (enabledSlot hd t u) :=
  (((measurable_kestenWindow _).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) (measurable_windowFreeCut hd _ t u.1 u.2)

/-- The contribution of an actual bounded physical cut to a public score, before taking its expectation. -/
def selectedCutMass (hd : 2≤d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) : ℝ≥0∞ :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := kestenWindow (cutWindow Q) Z.1
  ∑' u : List ℕ × ℕ, if enabledSlot hd t u Z then h (cutOutcome hd Q Z u (windowBond W Z.2.1 u)) else 0

/-- The bounded cut mass obtained by averaging each score over its whole candidate boundary. -/
def resampledCutMass (hd : 2≤d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) : ℝ≥0∞ :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := kestenWindow (cutWindow Q) Z.1
  ∑' u : List ℕ × ℕ, if enabledSlot hd t u Z then keyedBoundaryAverage Q W (u.1++[u.2]) (fun e ↦ h (cutOutcome hd Q Z u (nameBond Z.2.1 e))) else 0

/-- Public joint law obtained by counting the actual selected free edges. -/
def selectedCutLaw (p : CriticalOffspring) (hd : 2≤d) (t : ℕ) : Measure (PublicCutData d) :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  indexedCutMeasure (markedInputLaw p hd) (fun u Z ↦ if enabledSlot hd t u Z then 1 else 0)
    (fun u Z ↦ cutOutcome hd Q Z u (windowBond (kestenWindow (cutWindow Q) Z.1) Z.2.1 u))

/-- The weight of a specified physical candidate in an addressed slot. -/
def candidateWeight (hd : 2≤d) (t : ℕ) (u : List ℕ × ℕ) (e : BoundaryKey d) (Z : MarkedInput d) : ℝ≥0∞ :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W := kestenWindow (cutWindow Q) Z.1
  let v := u.1++[u.2]
  if enabledSlot hd t u Z ∧ e∈boundaryKeys Q W v then (keyedBoundarySum Q W v (fun _ ↦ 1))⁻¹ else 0

/-- The random denominator in the candidate's weight is measurable, including empty or infinite boundaries. -/
theorem measurable_candidateWeight (hd : 2≤d) (t : ℕ) (u : List ℕ × ℕ) (e : BoundaryKey d) : Measurable (candidateWeight hd t u e) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let W (Z : MarkedInput d) := kestenWindow (cutWindow Q) Z.1
  let v := u.1++[u.2]
  have inB (k : BoundaryKey d) : MeasurableSet {Z | k∈boundaryKeys Q (W Z) v} :=
    ((measurable_kestenWindow _).comp measurable_fst) (measurable_boundary_key Q v k)
  have card : Measurable (fun Z ↦ keyedBoundarySum Q (W Z) v (fun _ ↦ 1)) :=
    Measurable.tsum fun k ↦ measurable_const.ite (inB k) measurable_const
  exact card.inv.ite ((measurable_enabledSlot hd t u).inter (inB e)) measurable_const

/-- Public joint law assigning uniform conductance to every physical candidate of each selected free cut. -/
def resampledCutLaw (p : CriticalOffspring) (hd : 2≤d) (t : ℕ) : Measure (PublicCutData d) :=
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  indexedCutMeasure (markedInputLaw p hd) (fun u : (List ℕ × ℕ) × BoundaryKey d ↦ candidateWeight hd t u.1 u.2)
    (fun u Z ↦ cutOutcome hd Q Z u.1 (nameBond Z.2.1 u.2))

/-- Measurable evaluation of the public point belonging to the true selected bond. -/
theorem measurable_selectedPoint (hd : 2≤d) (t : ℕ) (u : List ℕ × ℕ) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    Measurable (fun Z ↦ cutOutcome hd Q Z u (windowBond (kestenWindow (cutWindow Q) Z.1) Z.2.1 u)) := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let B := cutWindow Q
  apply measurable_cutOutcome
  have view : Measurable (kestenView (d := d) B) := (((measurable_fullRead B).comp (measurable_kestenWindow _)).prodMap measurable_id)
  have h := (measurable_windowBond (d := d) u).comp view
  convert h using 1
  funext Z
  change windowBond (kestenWindow B Z.1) Z.2.1 u=windowBond (fullRead B (kestenWindow (withNeighbours B) Z.1)).1 Z.2.1 u
  rw [kesten_fullRead_sites]

/-- Measurability of every named physical candidate; the two keys retain multiplicity when endpoint sites coincide. -/
theorem measurable_candidatePoint (hd : 2≤d) (Q : Finset (Site d)) (u : List ℕ × ℕ) (e : BoundaryKey d) :
    Measurable (fun Z ↦ cutOutcome hd Q Z u (nameBond Z.2.1 e)) := by
  apply measurable_cutOutcome
  exact ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
    (((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)

/-- The addressed normalization factors give exactly a separate boundary average for each eligible slot. -/
theorem candidateWeight_sum (hd : 2≤d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞) (Z : MarkedInput d) :
    let Q := latticeCube (0 : Site d) (2*(t:ℝ))
    (∑' u : (List ℕ × ℕ) × BoundaryKey d, candidateWeight hd t u.1 u.2 Z*h (cutOutcome hd Q Z u.1 (nameBond Z.2.1 u.2)))=
      resampledCutMass hd t h Z := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  dsimp only; rw [ENNReal.tsum_prod']; apply tsum_congr; intro u
  by_cases yes : enabledSlot hd t u Z
  · simp only [candidateWeight,yes,true_and,ite_true,keyedBoundaryAverage,keyedBoundarySum]
    rw [←ENNReal.tsum_mul_left]; apply tsum_congr; intro e; split <;> simp [*]
  · simp [candidateWeight,yes]

/-- The two public laws integrate every measurable test against their respective pointwise cut masses. Both masses are themselves measurable in the original sample. -/
theorem cutLaw_integrals (p : CriticalOffspring) (hd : 2≤d) (t : ℕ) (h : PublicCutData d → ℝ≥0∞) (mh : Measurable h) :
    Measurable (selectedCutMass hd t h) ∧ Measurable (resampledCutMass hd t h) ∧
    (∫⁻ P, h P ∂selectedCutLaw p hd t)=∫⁻ Z, selectedCutMass hd t h Z ∂markedInputLaw p hd ∧
    (∫⁻ P, h P ∂resampledCutLaw p hd t)=∫⁻ Z, resampledCutMass hd t h Z ∂markedInputLaw p hd := by
  let Q := latticeCube (0 : Site d) (2*(t:ℝ))
  let _ : IsProbabilityMeasure (seedLaw p hd) := by unfold seedLaw; infer_instance
  have m₁ (u : List ℕ × ℕ) : Measurable (fun Z ↦ if enabledSlot hd t u Z then h (cutOutcome hd Q Z u (windowBond (kestenWindow (cutWindow Q) Z.1) Z.2.1 u)) else 0) :=
    (mh.comp (measurable_selectedPoint hd t u)).ite (measurable_enabledSlot hd t u) measurable_const
  have m₂ := fun (u : (List ℕ × ℕ) × BoundaryKey d) ↦ (measurable_candidateWeight hd t u.1 u.2).mul (mh.comp (measurable_candidatePoint hd Q u.1 u.2))
  refine ⟨Measurable.tsum m₁,?_,?_,?_⟩
  · have eq : (fun Z ↦ ∑' u : (List ℕ × ℕ) × BoundaryKey d, candidateWeight hd t u.1 u.2 Z*h (cutOutcome hd Q Z u.1 (nameBond Z.2.1 u.2)))=resampledCutMass hd t h :=
      funext (candidateWeight_sum hd t h)
    rw [←eq]; exact Measurable.tsum m₂
  · apply (indexedCutMeasure_integral (markedInputLaw p hd) (fun u Z ↦ if enabledSlot hd t u Z then (1:ℝ≥0∞) else 0)
        (fun u Z ↦ cutOutcome hd Q Z u (windowBond (kestenWindow (cutWindow Q) Z.1) Z.2.1 u))
        (fun u ↦ measurable_const.ite (measurable_enabledSlot hd t u) measurable_const) (measurable_selectedPoint hd t) h mh).trans
    apply lintegral_congr; intro Z; unfold selectedCutMass; apply tsum_congr; intro u
    by_cases test : enabledSlot hd t u Z <;> simp [test,Q]
  · apply (indexedCutMeasure_integral (markedInputLaw p hd) (fun u : (List ℕ × ℕ) × BoundaryKey d ↦ candidateWeight hd t u.1 u.2)
        (fun u Z ↦ cutOutcome hd Q Z u.1 (nameBond Z.2.1 u.2)) (fun u ↦ measurable_candidateWeight hd t u.1 u.2)
        (fun u ↦ measurable_candidatePoint hd Q u.1 u.2) h mh).trans
    exact lintegral_congr (candidateWeight_sum hd t h)

end BRW.Simplified.Dimer
