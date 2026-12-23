module

public import BRW.ObservationTransferFive
public import BRW.CutPotentialMoment
public import BRW.ObservedGeometryFive
public import BRW.OutsideWeightedFive
public import BRW.TraceBondEnergyFive
public import BRW.WalkHeatReturn

@[expose] public section

/-! Theorem 4.11. All estimates are explicit inputs. The observation law
mixes the actual finite-bond randomizations over the spatial Kesten law.
The exterior estimate is in its voltage form from §3.5, while telescoping
uses the signed conditional spine crossings. Lemma 3.9 identifies the two
currents before the Cauchy–Schwarz estimate is used. -/

noncomputable section
open LatticeProb MeasureTheory
open scoped ENNReal
namespace BRW.Five

abbrev CutIntensity := Observations 5 → Measure Cut.CutMark

def current (K : CutIntensity) (D : Observations 5) (e : Candidate D) : ℝ :=
  Cut.spineCurrent K D e.val

def potentialCurrent (K : CutIntensity) (D : Observations 5) (e : Candidate D) : ℝ :=
  conductance D e * ((Cut.crossingPotential K D e.val.1.carrier).toReal -
    (Cut.crossingPotential K D e.val.2.carrier).toReal)

def FinitePotentials (K : CutIntensity) (D : Observations 5) : Prop :=
  ∀ e : Candidate D, Cut.crossingPotential K D e.val.1.carrier ≠ ⊤ ∧
    Cut.crossingPotential K D e.val.2.carrier ≠ ⊤

/-- The two ways to state the exterior estimate agree when the currents
agree almost surely, even if different null-set representatives were used. -/
theorem outsideEstimate_congr (Q : Measure (Observations 5))
    {J I : (D : Observations 5) → Candidate D → ℝ} (heq : ∀ᵐ D ∂Q, J D = I D) :
    OutsideEstimate Q id J ↔ OutsideEstimate Q id I := by
  have hint (s : ℝ) : (∫⁻ D, outsideEnergy D (J D) s ∂Q) =
      ∫⁻ D, outsideEnergy D (I D) s ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [heq] with D hD
    rw [hD]
  unfold OutsideEstimate
  simp only [id_eq, hint]

theorem current_eq_potentialCurrent_ae {U : Type*} [MeasurableSpace U]
    {p : CriticalOffspring} {ν : Measure U} {view : U → Cut.SpatialTree 5}
    {Q : Measure (Observations 5)} [IsProbabilityMeasure Q] {K : CutIntensity}
    (hCut : Cut.CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : Cut.PalmNormalized p ν view) (hDis : Cut.RepresentsCutIntensity p Q K)
    (hReg : Cut.GradientRegularity Q K) (hFinite : ∀ᵐ D ∂Q, FinitePotentials K D) :
    ∀ᵐ D ∂Q, current K D = potentialCurrent K D := by
  filter_upwards [Cut.cutGradient_ae hCut hView hPalm hDis hReg, hFinite] with D hGrad hFin
  exact funext fun e ↦ hGrad e.val e.property (hFin e).1 (hFin e).2

def AlmostEveryDraw (p : CriticalOffspring) (P : SpatialSample 5 → Observations 5 → Prop) : Prop :=
  ∀ᵐ ω ∂spatialLaw p 5, ∀ hf : FiniteFibers ω, ∀ᵐ z ∂drawLaw ω hf, P ω (observed ω z)

abbrev traceEnergy (ω : SpatialSample 5) := killedVoltageEnergy (spatialTrace 0 ω) (traceRoot 0 ω)

/-- Lemma 4.4 on the true conditional spine current, for the sequence ηₙ. -/
def TelescopeEstimate (p : CriticalOffspring) (K : CutIntensity) : Prop :=
  AlmostEveryDraw p (fun ω D ↦ Telescope D (current K D) (traceKilledVoltage 0 ω))

/-- Lemma 4.9, beyond a sample-dependent dyadic cutoff, uniform in ηₙ.
Only bonds with a candidate need appear in the upper bound. -/
def ShellEstimate (p : CriticalOffspring) : Prop :=
  AlmostEveryDraw p (fun ω D ↦ EventualShellEnergy D (traceKilledVoltage 0 ω) (traceEnergy ω))

/-- The capacity criterion on the fixed trace, using precisely the walk law
and the event in the project's main statement. -/
theorem traceReturnProb_zero_of_energy {d : ℕ} (y : Site d) (ω : SpatialSample d)
    (h : RootEnergyLowerBound (spatialTrace y ω) (traceRoot y ω)) : traceReturnProb y ω = 0 := by
  have hn (x : visitedSites y ω) : ((spatialTrace y ω).neighborFinset x).Nonempty := by
    rw [traceNeighborFinset_eq]
    exact traceNeighbors_nonempty y ω x
  simpa only [traceReturnProb, traceNeighborFinset_eq] using
    returnsInfinitelyOften_null_of_summable (spatialTrace y ω) hn (traceRoot y ω)
      (summable_heat_of_rootEnergyLowerBound (traceConnected y ω) h)

/-- The analytic end of the argument. Assuming the weighted current bound
directly makes the exchange law and the exterior estimate unnecessary here. -/
theorem transience_of_weighted (p : CriticalOffspring) (K : CutIntensity)
    (hWeighted : AlmostEveryDraw p (fun _ D ↦ WeightedCurrent D (current K D)))
    (hTelescope : TelescopeEstimate p K) (hShell : ShellEstimate p) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  filter_upwards [finite_bondTerminals_ae p (d := 5) (by decide) 0,
    hWeighted, hTelescope, hShell] with ω hf hw ht hs
  have hg := treeRandomization_geometry (y := (0 : Site 5)) (δ := ω.2)
    (T := TreeSet ω) (root_mem_ordinaryTree _) hf
  obtain ⟨z, hz, hW, hT, hS⟩ :=
    (hg.and ((hw hf).and ((ht hf).and (hs hf)))).exists
  let D := observed ω z
  have hp := observeDraw_finiteBondEnergy ω z.1 z.2
  have hAll := shellEnergy_of_eventual D _ _ hz.1 hp hS
  have hlow := energy_lower_bound D _ _ _ (killedVoltageEnergy_nonneg _ _) hz.1 hz.2 hW hT hAll
  exact traceReturnProb_zero_of_energy 0 ω (rootEnergyLowerBound_of_killedVoltageEnergy _ hlow)

/-- Lemma 3.9 turns the potential version of Proposition 3.10 into the
weighted estimate on the signed crossings. The finite core is supplied on
the actual draw, so its expectation need not be finite. -/
theorem weighted_current_of_cut_outside {U : Type*} [MeasurableSpace U]
    {p : CriticalOffspring} {ν : Measure U} {view : U → Cut.SpatialTree 5}
    {Q : Measure (Observations 5)} [IsProbabilityMeasure Q] {K : CutIntensity}
    (hCut : Cut.CuttingIdentityStatement p ν view)
    (hView : Measurable view) (hPalm : Cut.PalmNormalized p ν view)
    (hDis : Cut.RepresentsCutIntensity p Q K) (hReg : Cut.GradientRegularity Q K)
    (hFinite : ∀ᵐ D ∂Q, FinitePotentials K D)
    (hOutside : OutsideEstimate Q id (potentialCurrent K))
    (hTailMeas : ∀ k, AEMeasurable (fun D ↦
      outsideEnergy D (potentialCurrent K D) (outsideScale k)) Q) :
    ∀ᵐ D ∂Q, FiniteCore D → WeightedCurrent D (current K D) := by
  filter_upwards [current_eq_potentialCurrent_ae hCut hView hPalm hDis hReg hFinite,
    weightedCurrent_ae_of_outside Q id (potentialCurrent K) hOutside hTailMeas]
    with D heq hW hCore
  rw [heq]
  exact hW hCore

end BRW.Five

namespace BRW
open Five

/-- The five-dimensional conjunct of `MainTheoremStatement`, conditional
on cutting, the conditional cut intensity, and the stated estimates. -/
theorem transience_conditional {U : Type*} [MeasurableSpace U] (p : CriticalOffspring)
    (ν : Measure U) (view : U → Cut.SpatialTree 5) (K : CutIntensity)
    (hCut : Cut.CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : Cut.PalmNormalized p ν view)
    (hObsMeas : AEMeasurable observationGivenTree (spatialLaw p 5))
    (hDis : Cut.RepresentsCutIntensity p (observationLaw p) K)
    (hReg : Cut.GradientRegularity (observationLaw p) K)
    (hFinite : ∀ᵐ D ∂observationLaw p, FinitePotentials K D)
    (hOutside : OutsideEstimate (observationLaw p) id (potentialCurrent K))
    (hTailMeas : ∀ k, AEMeasurable (fun D ↦ outsideEnergy D
      (potentialCurrent K D) (outsideScale k)) (observationLaw p))
    (hTelescope : TelescopeEstimate p K) (hShell : ShellEstimate p) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  let _ := observationLaw_probability hObsMeas
  have hW := weighted_current_of_cut_outside hCut hView hPalm hDis hReg hFinite hOutside hTailMeas
  apply transience_of_weighted p K _ hTelescope hShell
  filter_upwards [ae_draw_of_ae_observation hObsMeas hW] with ω hw hf
  filter_upwards [hw hf] with z hz
  exact hz (observeDraw_finiteCore (root_mem_ordinaryTree _) z.1 z.2)

/-- One can instead specify the observation marginal by disintegration and
the normalization at the first spine edge. A forest moment at radius zero
supplies simultaneous finiteness of the potentials. -/
theorem transience_conditional_of_rootNormalized {U : Type*} [MeasurableSpace U]
    (p : CriticalOffspring) (ν : Measure U) (view : U → Cut.SpatialTree 5)
    (Q : Measure (Observations 5)) (K : CutIntensity)
    (hCut : Cut.CuttingIdentityStatement p ν view) (hView : Measurable view)
    (hPalm : Cut.PalmNormalized p ν view)
    (hDis : Cut.RepresentsCutIntensity p Q K) (hNorm : Cut.RootNormalized Q K)
    (hReg : Cut.GradientRegularity Q K)
    (hInvTest : Cut.measurableTest Cut.inverseBoundary) (hMoment : Cut.ForestInverseMoment p ν view)
    (hOutside : OutsideEstimate Q id (potentialCurrent K))
    (hTailMeas : ∀ k, AEMeasurable (fun D ↦ outsideEnergy D
      (potentialCurrent K D) (outsideScale k)) Q)
    (hTelescope : TelescopeEstimate p K) (hShell : ShellEstimate p) :
    ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0 := by
  let _ := Cut.observation_probability_of_rootNormalized hDis hNorm
  have hfinite : ∀ᵐ D ∂Q, FinitePotentials K D := by
    filter_upwards [Cut.crossingPotential_finite_of_forestMoment hCut hView hPalm hDis
      hInvTest hMoment] with D hD e
    exact ⟨hD _, hD _⟩
  have hW := weighted_current_of_cut_outside hCut hView hPalm hDis hReg hfinite hOutside hTailMeas
  apply transience_of_weighted p K _ hTelescope hShell
  filter_upwards [Cut.transfer_cut_observation_ae hDis hW] with ω hω hf
  obtain ⟨_, hz⟩ := hω
  filter_upwards [hz] with z h
  exact h (observeDraw_finiteCore (root_mem_ordinaryTree _) z.1 z.2)

end BRW

namespace BRW.Five

open Cut

/-- Proposition 3.12, Step 2. The visit exchange applies to a countable
cover of the candidates, and both potentials are finite on that same event. -/
theorem current_eq_potentialCurrent_of_visits {p : CriticalOffspring}
    {Q : Measure (Observations 5)} [IsProbabilityMeasure Q] {K : CutIntensity}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hReg : GradientRegularity Q K) (hFinite : ∀ᵐ D ∂Q, FinitePotentials K D) :
    ∀ᵐ D ∂Q, current K D = potentialCurrent K D := by
  filter_upwards [cutGradient_ae_of_visitCut hCut hDis hReg, hFinite] with D hG hF
  exact funext fun e ↦ hG e.val e.property (hF e).1 (hF e).2

/-- Lemma 4.10 for the signed current on the actual draw. Transport the
measurable tails and their mean bound together, then use the finite core
of the observed network. -/
theorem weightedCurrent_draw_of_visits {p : CriticalOffspring}
    {Q : Measure (Observations 5)} {K : CutIntensity}
    (hCut : VisitCutIdentity p) (hDis : RepresentsCutIntensity p Q K)
    (hNorm : RootNormalized Q K) (hReg : GradientRegularity Q K)
    (hFinite : ∀ᵐ D ∂Q, FinitePotentials K D)
    (hOut : OutsideEstimate Q id (potentialCurrent K))
    (hMeas : ∀ k, AEMeasurable
      (fun D ↦ outsideEnergy D (potentialCurrent K D) (outsideScale k)) Q) :
    AlmostEveryDraw p (fun _ D ↦ WeightedCurrent D (current K D)) := by
  let _ := observation_probability_of_rootNormalized hDis hNorm
  have heq := current_eq_potentialCurrent_of_visits hCut hDis hReg hFinite
  have hTail (k : ℕ) :
      AEMeasurable (fun D ↦ outsideEnergy D (current K D) (outsideScale k)) Q := by
    apply (hMeas k).congr
    filter_upwards [heq] with D hD
    rw [hD]
  have hW := weightedCurrent_ae_of_outside Q id (current K)
    ((outsideEstimate_congr Q heq).mpr hOut) hTail
  filter_upwards [transfer_cut_observation_ae hDis hW] with ω hω hf
  obtain ⟨_, hz⟩ := hω
  filter_upwards [hz] with z h
  exact h (observeDraw_finiteCore (root_mem_ordinaryTree _) z.1 z.2)

end BRW.Five
