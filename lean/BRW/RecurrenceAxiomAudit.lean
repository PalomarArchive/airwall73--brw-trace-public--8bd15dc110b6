module

public import BRW.RecurrenceConditional
public import BRW.RecurrenceIndependentColors
public import BRW.RecurrenceEntrance
public import Lean.Util.CollectAxioms
import all BRW.Tree
import all BRW.Spatial
import all BRW.Model
import all BRW.OccupationKernel
import all BRW.OccupationStatement
import all BRW.Occupation
import all BRW.FreshDegree
import all BRW.SpineMoment
import all BRW.Generation
import all BRW.PositionLaw
import all BRW.OccupationIdentity
import all BRW.OccupationHeat
import all BRW.OccupationBound
import all BRW.CubeSum
import all BRW.MeanOccupation
import all BRW.RecurrenceColonies
import all BRW.RecurrenceColonyWeights
import all BRW.UniformNames
import all BRW.RecurrenceMarkedLaw
import all BRW.RecurrenceColonyGeometry
import all BRW.RecurrenceContacts
import all BRW.RecurrenceColonyCuts
import all BRW.RecurrenceExchange
import all BRW.RecurrenceFreeTree
import all BRW.RecurrenceColoring
import all BRW.RecurrenceColonyMarks
import all BRW.RecurrenceObservation
import all BRW.RecurrenceMeasurableColonies
import all BRW.RecurrenceWiredConstruction
import all BRW.RecurrenceObservableGeometry
import all BRW.RecurrenceMeasurableRay
import all BRW.RecurrenceHiddenNetwork
import all BRW.RecurrencePublicCandidates
import all BRW.RecurrenceQuotientTree
import all BRW.Bush
import all BRW.RecurrenceQuotientEnds
import all BRW.RecurrenceKestenEnds
import all BRW.RecurrenceBlocks
import all BRW.RecurrenceSpineCuts
import all BRW.RecurrenceBlockGeometry
import all BRW.RecurrenceFrozenComponents
import all BRW.RecurrencePublicViability
import all BRW.RecurrenceMeasurableObservation
import all BRW.RecurrencePhysicalFreeLabels
import all BRW.Walk
import all BRW.MainStatement
import all BRW.TraceCapacityCriterion
import all BRW.RecurrenceEnergy
import all BRW.WalkHeatReturn
import all BRW.RecurrenceWalk
import all BRW.RecurrenceTrace
import all BRW.RecurrenceProjectedSpine
import all BRW.RecurrenceMeasurableIncidences
import all BRW.RecurrenceFromRealization
import all BRW.RecurrenceCanonicalNetwork
import all BRW.RecurrenceRealizedNetwork
import all BRW.RecurrenceThomson
import all BRW.RecurrencePublicExchange
import all BRW.MergedStarDimension
import all BRW.CutEternalTree
import all BRW.MatchingPolynomial
import all BRW.ShearerMatching
import all BRW.CompletedMatching
import all BRW.IndependentCompletions
import all BRW.StarTerminals
import all BRW.StarObservations
import all BRW.BondSides
import all BRW.CutForest
import all BRW.ObservedNetwork
import all BRW.TreeCompletion
import all BRW.StarTerminalFiniteness
import all BRW.CuttingStatement
import all BRW.RecurrenceDeletionBound
import all BRW.RecurrenceInsertionGadget
import all BRW.RecurrenceInsertionMass
import all BRW.RecurrenceInsertionValid
import all BRW.RecurrenceWeightFinite
import all BRW.RecurrenceWeightInduction
import all BRW.RecurrenceDerivedWeights
import all BRW.RecurrenceConditional
import all BRW.RecurrenceIndependentColors
import all BRW.RecurrenceEntrance

@[expose] public section

/-! Check the type against the existing statement and inspect all constants
in the imported recurrence modules, including private proof helpers. -/

open MeasureTheory BRW BRW.Recurrence

example (hFive : ∀ p : CriticalOffspring, ∀ᵐ ω ∂spatialLaw p 5, traceReturnProb 0 ω = 0)
    (hHigh : ∀ (p : CriticalOffspring) (d : ℕ) [NeZero d], 6 ≤ d →
      PublicUniformExchange (section5Weights p d) (gamma (section5Weights p d)) ∧
        ContactsGrowLinearly (spatialLaw p d) contactCount) : MainTheoremStatement := by
  refine ⟨hFive, ?_⟩
  intro p d _ hd
  obtain ⟨he,hc⟩ := hHigh p d hd
  exact recurrence_conditional p d hd he hc

#check BRW.recurrence_conditional
#print axioms BRW.Colonies.adjacent_not_both_buds
#print axioms BRW.Colonies.unique_core_site
#print axioms BRW.Colonies.finite_colonies_ae
#print axioms BRW.Colonies.WeightExpansion.fixedSubsetLaw
#print axioms BRW.Colonies.colonyWeight_ne_top
#print axioms BRW.Colonies.colonyWeight_deletion_bound
#print axioms BRW.Colonies.entranceInvariant
#print axioms BRW.Colonies.colonyWeight_relabel
#print axioms BRW.Colonies.WeightExpansion.B_relabel
#print axioms BRW.Recurrence.section5Weights
#print axioms BRW.Recurrence.fixedSubsetDraws_independent
#print axioms BRW.Recurrence.colors_and_names_law
#print axioms BRW.Recurrence.spatial_spine_root_sides_finite_ae
#print axioms BRW.Recurrence.finite_frozen_components_ae
#print axioms BRW.Recurrence.measurable_observe
#print axioms BRW.Recurrence.publicUniformExchange_iff
#print axioms BRW.Recurrence.gamma_realized_ae
#print axioms BRW.Recurrence.gamma_resistance_formula
#print axioms BRW.Recurrence.successfulContactSum_top_ae
#print axioms BRW.Recurrence.gamma_reciprocalSum_top_ae
#print axioms BRW.Recurrence.traceReturnProb_one_of_resistance_top
#print axioms BRW.recurrence_conditional

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for modName in env.header.moduleNames do
    unless modName.toString.startsWith "BRW.Recurrence" do continue
    modules := modules.insert modName
    let some idx := env.getModuleIdx? modName | throwError "Missing module: {modName}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      count := count + 1
      if info.isAxiom then throwError "Unproved kernel declaration: {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses an unexpected foundational dependency {ax}"
  if count == 0 then throwError "No recurrence declarations found"
  logInfo m!"Audited {count} constants across {modules.toList.length} imported recurrence modules. Allowed axioms: {allowed}."
