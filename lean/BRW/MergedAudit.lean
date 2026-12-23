module

import all BranchingProcess.Field
import all BranchingProcess.Word
import all BranchingProcess.Sample
import all BRW.Tree
import all BRW.RegistryModel
import all LatticeProb.Lattice.Site
import all LatticeProb.Walk.SimpleRandomWalkKernels.Basic
import all LatticeProb.Walk.SimpleRandomWalkKernels.Path
import all LatticeProb.Walk.Infinite
import all BRW.Spatial
import all BRW.Model
import all BRW.Walk
import all BRW.MainStatement
import all BRW.SimplifiedSegment
import all BRW.SimplifiedSegmentLaw
import all BRW.SimplifiedSegmentCode
import all BRW.SimplifiedTreeWindow
import all BRW.SimplifiedRayFlux
import all BRW.SimplifiedWindowPairing
import all BRW.SimplifiedWindowLaw
import all BRW.SimplifiedObservedSegment
import all BRW.SimplifiedTreeSegment
import all BRW.SimplifiedSegmentTheorem
import all BRW.MergedNetwork
import all BRW.MergedContraction
import all BRW.MergedMarkov
import all BRW.MergedVoltage
import all BRW.MergedCurrent
import all BRW.MergedThomson
import all BRW.MergedTrace
import all BRW.MergedTraceWalk
import all BRW.RegistryNetwork
import all BRW.MergedStarDimension
import all BRW.CutEternalTree
import all BRW.MatchingPolynomial
import all BRW.ShearerMatching
import all BRW.CompletedMatching
import all BRW.IndependentCompletions
import all BRW.StarTerminals
import all BRW.UniformNames
import all BRW.StarObservations
import all BRW.BondSides
import all BRW.CutForest
import all BRW.ObservedNetwork
import all BRW.TreeCompletion
import all BRW.OccupationKernel
import all BRW.OccupationStatement
import all BRW.Occupation
import all BRW.FreshDegree
import all BRW.SpineMoment
import all BRW.Generation
import all BRW.PositionLaw
import all BRW.OccupationIdentity
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRW
import all BRW.OccupationHeat
import all BRW.OccupationBound
import all BRW.CubeSum
import all LatticeProb.Walk.SimpleRandomWalkKernels.Lazy
import all LatticeProb.Walk.SimpleRandomWalkKernels.OneDim
import all LatticeProb.Walk.SimpleRandomWalkKernels.Decomp
import all LatticeProb.Walk.SimpleRandomWalkKernels.LazyBox
import all LatticeProb.Walk.SimpleRandomWalkKernels.Moment
import all LatticeProb.Walk.SimpleRandomWalkKernels.Series
import all LatticeProb.Walk.SimpleRandomWalkKernels.GreenBounds
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWGauss
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWDecomp
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWOneDim
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWSup
import all LatticeProb.Walk.SimpleRandomWalkKernels.OneDimGauss
import all LatticeProb.Walk.SimpleRandomWalkKernels.S1Gauss
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWGaussBound
import all LatticeProb.Prob.ProductMeasuresAndResampling.IID
import all LatticeProb.Parking.ParticleHole
import all LatticeProb.Combinatorics.Finset.Rank
import all LatticeProb.Parking.ParticleHoleLemmas
import all LatticeProb.Walk.GreenAndPotential.Shells
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWDiag
import all LatticeProb.Walk.GreenAndPotential.GreenSq
import all LatticeProb.Walk.GreenAndPotential.VarianceScale
import all LatticeProb.Walk.GreenAndPotential.WindowD4
import all LatticeProb.Walk.GreenAndPotential.Correlation
import all LatticeProb.Walk.GreenAndPotential.Green
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWGreenSup
import all LatticeProb.Walk.GreenAndPotential.GreenIdentity
import all LatticeProb.Walk.GreenAndPotential.SimpleTransfer
import all LatticeProb.Walk.GreenAndPotential.Ball
import all LatticeProb.Walk.GreenAndPotential.GreenPointwise
import all BRW.MeanOccupation
import all BRW.StarTerminalFiniteness
import all BRW.CuttingStatement
import all BRW.RecurrenceContacts
import all BRW.RecurrenceColonies
import all BRW.RecurrenceColonyWeights
import all BRW.Bush
import all BRW.ProofContactsGrowLinearly
import all BRW.RecurrenceKestenEnds
import all BRW.OrdinarySpatial
import all BRW.CutVisitData
import all BRW.CrossingPotentialConditional
import all BRW.ObservationMeasurabilityFive
import all BRW.FiveObservationLaw
import all BRW.ObservationTransferFive
import all BRW.CutPotentialMoment
import all BRW.FiveDimensionalEstimates
import all BRW.StarNetworkProperties
import all BRW.ObservedGeometryFive
import all BRW.OutsideWeightedFive
import all BRW.FiveShellExtension
import all LatticeProb.Graph.Basic
import all LatticeProb.Network.Basic
import all LatticeProb.Graph.Walk
import all LatticeProb.Graph.Scenery
import all LatticeProb.Graph.Setting
import all LatticeProb.Graph.Odometer
import all LatticeProb.Graph.WalkLemmas
import all LatticeProb.Graph.Recursion
import all LatticeProb.Graph.Representation
import all LatticeProb.Graph.Green
import all LatticeProb.Graph.HeatBasic
import all LatticeProb.Network.Killed
import all LatticeProb.Network.KilledGreen
import all LatticeProb.Network.Variational
import all LatticeProb.Network.Flow
import all LatticeProb.Network.NashWilliams
import all LatticeProb.Network.Series
import all LatticeProb.Network.MaximumPrinciple
import all LatticeProb.Network.Escape
import all LatticeProb.Network.FirstReturn
import all BRW.TraceCapacityCriterion
import all BRW.KilledTraceVoltage
import all BRW.FiveUpstreamStatements
import all BRW.TraceBondEnergyFive
import all LatticeProb.Graph.Reach
import all BRW.WalkHeatReturn
import all BRW.TransienceConditional
import all BRW.SpineCandidates
import all BRW.SpineEdgeOrientation
import all BRW.KilledVoltageIdentification
import all LatticeProb.Graph.Zd
import all LatticeProb.Walk.LocalLimitTheorem.BinomWindow
import all LatticeProb.Walk.SimpleRandomWalkKernels.SchedExtra
import all LatticeProb.Walk.SimpleRandomWalkKernels.P1Grad
import all LatticeProb.Walk.SimpleRandomWalkKernels.LazyGrad
import all LatticeProb.Walk.SimpleRandomWalkKernels.GaussSeries
import all LatticeProb.Walk.SimpleRandomWalkKernels.GRGrad
import all LatticeProb.Walk.SimpleRandomWalkKernels.SRWGreenGrad
import all BRW.ProofTelescopeEstimate
import all BRW.SimplifiedDisplacement
import all LatticeProb.Network.HarmonicAlgebra
import all LatticeProb.Network.Dirichlet
import all BRW.ProofEmptyBondOccupation
import all BRW.ProofFullCubeGradient
import all BRW.ProofOutsideEstimate
import all BRW.ProofOrdinaryRadiusTail
import all BRW.OrdinaryStopping
import all BRW.OrdinaryPoint
import all BRW.ProofZhuVisitDeficit
import all BRW.ProofShellEstimate
import all BRW.SimplifiedRoutedPath
import all BRW.SimplifiedSpineFlow
import all BRW.RecurrenceMarkedLaw
import all BRW.RecurrencePlanePrefixDensity
import all BRW.RecurrencePrefixEnumeration
import all BRW.ProofCuttingIdentity
import all BRW.ProofCutIntensity
import all BRW.SimplifiedConditionalFlow
import all BRW.RecurrenceEnergy
import all BRW.SimplifiedResistance
import all BRW.MergedTraceEnergy
import all BRW.SimplifiedFiniteSpine
import all BRW.SimplifiedPairPrefixes
import all BRW.SimplifiedSpineReversal
import all BRW.SimplifiedReverseFields
import all BRW.SimplifiedReverseGeometry
import all BRW.SimplifiedPairReversal
import all BRW.SimplifiedPairBijection
import all BRW.SimplifiedSpineMoments
import all BRW.RecurrenceColonyGeometry
import all BRW.RecurrenceColonyCuts
import all BRW.RecurrenceExchange
import all BRW.RecurrenceFreeTree
import all BRW.RecurrenceColoring
import all BRW.RecurrenceColonyMarks
import all BRW.RecurrenceObservation
import all BRW.RecurrenceMeasurableColonies
import all BRW.RecurrenceWiredConstruction
import all BRW.RecurrenceObservableGeometry
import all BRW.RecurrencePublicCandidates
import all BRW.RecurrenceMeasurableObservation
import all BRW.RecurrencePhysicalFreeLabels
import all BRW.RecurrenceSpineCuts
import all BRW.RecurrenceNamedCut
import all BRW.RecurrenceMeasurableRay
import all BRW.RecurrenceHiddenNetwork
import all BRW.RecurrenceQuotientTree
import all BRW.RecurrenceQuotientEnds
import all BRW.RecurrenceBlocks
import all BRW.RecurrenceBlockGeometry
import all BRW.RecurrenceFrozenComponents
import all BRW.RecurrencePublicViability
import all BRW.RecurrenceWalk
import all BRW.RecurrenceTrace
import all BRW.RecurrenceProjectedSpine
import all BRW.RecurrenceMeasurableIncidences
import all BRW.RecurrenceFromRealization
import all BRW.RecurrenceCanonicalNetwork
import all BRW.RecurrencePublicExchange
import all BRW.RecurrencePairExchange
import all BRW.RecurrenceExchangeCylinders
import all BRW.RecurrenceSingleBoundaryEdge
import all BRW.RecurrenceNamedTreeBalance
import all BRW.RecurrenceNamedPrefixFibres
import all BRW.RecurrencePlaneAssembly
import all BRW.RecurrenceEntrance
import all BRW.RecurrenceFiniteReconnection
import all BRW.RecurrenceAssembledReadings
import all BRW.RecurrencePrefixSeedLaw
import all BRW.RecurrenceLocalReadingDensity
import all BRW.ProofLocalReadingDensity
import all BRW.ProofGluingFibreIdentification
import all BRW.ProofGluingReconstruction
import all BRW.SimplifiedCutMarginal
import all BRW.SimplifiedRootPairing
import all BRW.SimplifiedTwoSidedPairing
import all BRW.SimplifiedPairTerminals
import all BRW.SimplifiedNamedPairing
import all BRW.SimplifiedPairBoundary
import all BRW.SimplifiedPairGeometry
import all BRW.SimplifiedEndpointPorts
import all BRW.SimplifiedEndpointCuts
import all BRW.SimplifiedEndpointParticles
import all BRW.SimplifiedVacantNetwork
import all BRW.SimplifiedEndpointRayTest
import all BRW.MergedPortAddress
import all BRW.MergedPortFibre
import all BRW.MergedProductDraw
import all BRW.MergedPortLaw
import all BRW.MergedPortRead
import all BRW.MergedStarDraw
import all BRW.MergedStarGraph
import all BRW.MergedStarWindows
import all BRW.MergedLocalCuts
import all BRW.MergedPortBox
import all BRW.MergedLocalFiniteness
import all BRW.MergedPortComplete
import all BRW.MergedPortSide
import all BRW.EternalVisits
import all BRW.EternalAncestor
import all BRW.EternalReroot
import all BRW.ProofCuttingIdentityFinal
import all BRW.RecurrenceRealizedNetwork
import all BRW.RecurrenceThomson
import all BRW.RecurrenceDeletionBound
import all BRW.RecurrenceInsertionGadget
import all BRW.RecurrenceInsertionMass
import all BRW.RecurrenceInsertionValid
import all BRW.RecurrenceWeightFinite
import all BRW.RecurrenceWeightInduction
import all BRW.RecurrenceDerivedWeights
import all BRW.RecurrenceConditional
import all BRW.RecurrenceFromCutPairBalance
import all BRW.ProofGluingIdentifications
import all BRW.RecurrenceUnconditional
import all BRW.TransienceOfZhu
import all BRW.CutVisitExchange
import all BRW.MergedWindowTest
import all BRW.MergedWindowCompare
import all BRW.SimplifiedAnnulus
import all BRW.SimplifiedLocal
import all BRW.MergedAnnularWeight
import all BRW.MergedDensity
import all BRW.MergedDensityLimit
import all BRW.MergedAnnularPrefix
import all BRW.SimplifiedEndpointIncidences
import all BRW.SimplifiedEndpointCharts
import all BRW.SimplifiedEndpointCoordinates
import all BRW.SimplifiedEndpointSites
import all BRW.SimplifiedEndpointTruePairs
import all BRW.SimplifiedPairObservation
import all BRW.SimplifiedPooledForest
import all BRW.SimplifiedNamedBoundary
import all BRW.SimplifiedEndpointRelabel
import all BRW.SimplifiedEndpointRandomization
import all BRW.SimplifiedEndpointRayTransport
import all BRW.SimplifiedBoundarySum
import all BRW.SimplifiedEndpointPairLaw
import all BRW.MergedEarlyCharts
import all BRW.MergedEarlySum
import all BRW.MergedWindowStable
import all BRW.MergedPortKappa
import all BRW.MergedWindowBound
import all BRW.MergedAnnularLimit
import all BRW.MergedAnnularAverage
import all BRW.MergedAnnularOscillation
import all BRW.MergedAnnularStable
import all BRW.MergedWindowLimit
import all BRW.MergedPooledRadius
import all BRW.MergedJoinHit
import all BRW.EternalInverse
import all BRW.MainRefFree
import all BRW.SimplifiedStarEstimates
import all BRW.MergedTerminalTips
import all BRW.MergedJoinCost
import all BRW.MergedJoinEstimate
import all BRW.MergedAnnulusCost
import all BRW.MergedStarSpine
import all BRW.MergedStarPathLaw
import all BRW.MergedStarBounds
import all BRW.MergedBoxEvents
import all BRW.MergedConditional
import all BRW.MergedHits
import all BRW.MergedBoxFibre
import all BRW.MergedBoxRecovery
import all BRW.MergedBoxUniqueness
import all BRW.MergedWindowCap
import all BRW.MergedSelectors
import all BRW.MergedCutOccurrences
import all BRW.MergedStarPosterior
import all BRW.MergedStarExchange
import all BRW.MergedWindowExchange
import all BRW.MergedWindowLocalized
import all BRW.MergedLocalSelector
import all BRW.MergedEndpointPosterior
import all BRW.MergedStarEvents
import all BRW.MergedStarReindex
import all BRW.MergedStarFlux
import all BRW.MergedStarSegment
import all BRW.MergedStarFull
import all BRW.MergedStarLimit
import all BRW.MergedStarCharge
import all BRW.MergedStarMonotone
import all BRW.MergedWindowCharge
import all BRW.MergedStarSandwich
import all BRW.MergedEndpointEnergy
import all BRW.SimplifiedHole
import all BRW.SimplifiedForestFrontier
import all BRW.SimplifiedForestSearch
import all BRW.SimplifiedForestBalance
import all BRW.SimplifiedBushLaw
import all BRW.SimplifiedParticleTally
import all BRW.SimplifiedOffspringRecord
import all BRW.SimplifiedForestAverage
import all BRW.SimplifiedForestInspection
import all BRW.SimplifiedForestNorm
import all BRW.SimplifiedStoppedForest
import all BRW.SimplifiedForestTail
import all BRW.SimplifiedSpineAvoidance
import all BRW.SimplifiedSideBushes
import all BRW.SimplifiedBondCounts
import all BRW.SimplifiedBondProjection
import all BRW.SimplifiedShiftKernel
import all BRW.SimplifiedRouteLaw
import all BRW.SimplifiedRouteExpansion
import all BRW.SimplifiedRouteColumn
import all BRW.SimplifiedObservedRoutes
import all BRW.SimplifiedShiftProjection
import all BRW.SimplifiedShiftVisits
import all BRW.SimplifiedShellSum
import all BRW.SimplifiedShellVisits
import all BRW.SimplifiedLargeDisplacement
import all BRW.SimplifiedSmallDisplacement
import all BRW.SimplifiedExteriorLaw
import all BRW.SimplifiedHoleShell
import all BRW.SimplifiedVisitMoments
import all BRW.SimplifiedExceptionalEnergy
import all BRW.SimplifiedShellEstimate
import all BRW.SimplifiedKestenHole
import all BRW.SimplifiedExteriorCore
import all BRW.SimplifiedMain
import all BRW.MergedShell
import all BRW.MergedFlow
import all BRW.SimplifiedDimers
import all BRW.SimplifiedDimerWeight
import all BRW.SimplifiedDimerObservation
import all BRW.SimplifiedDimerInsertion
import all BRW.SimplifiedDimerGraft
import all BRW.SimplifiedDimerBoundary
import all BRW.SimplifiedDimerLabels
import all BRW.SimplifiedDimerDeletion
import all BRW.SimplifiedDimerCoefficients
import all BRW.SimplifiedDimerMarking
import all BRW.SimplifiedDimerRepresentatives
import all BRW.SimplifiedDimerInventoryCode
import all BRW.SimplifiedStoppedDimer
import all BRW.SimplifiedDimerReroot
import all BRW.SimplifiedDimerConfigurationSum
import all BRW.SimplifiedDimerEntrance
import all BRW.SimplifiedDimerMarkKernel
import all BRW.MergedMarkMass
import all BRW.SimplifiedDimerPublicLaw
import all BRW.SimplifiedDimerRayCuts
import all BRW.MergedPattern
import all BRW.MergedTrialLaw
import all BRW.MergedSuccessEvent
import all BRW.SimplifiedDimerOffspring
import all BRW.SimplifiedDimerBranchLaw
import all BRW.SimplifiedDimerRelabelling
import all BRW.SimplifiedDimerMarkedProduct
import all BRW.SimplifiedDimerForestDensity
import all BRW.SimplifiedDimerVacancy
import all BRW.SimplifiedDimerForestSites
import all BRW.SimplifiedDimerForestOccurrences
import all BRW.SimplifiedDimerNamedDensity
import all BRW.SimplifiedDimerEndpointPrefix
import all BRW.SimplifiedDimerOrdinarySlot
import all BRW.SimplifiedDimerBranchDomain
import all BRW.SimplifiedDimerBranchCylinders
import all BRW.SimplifiedDimerActualConfig
import all BRW.SimplifiedDimerPointedLaw
import all BRW.SimplifiedDimerEndpointDecode
import all BRW.SimplifiedDimerEndpointShape
import all BRW.SimplifiedDimerGapSites
import all BRW.SimplifiedDimerEndpointDensity
import all BRW.SimplifiedDimerShapeOwners
import all BRW.SimplifiedDimerAssignmentRecovery
import all BRW.SimplifiedDimerEndpointMarks
import all BRW.SimplifiedDimerActualShape
import all BRW.SimplifiedDimerVacantShape
import all BRW.SimplifiedDimerNameRanks
import all BRW.SimplifiedDimerMarkRelabel
import all BRW.SimplifiedDimerRankedEndpoint
import all BRW.SimplifiedDimerTableRecovery
import all BRW.SimplifiedDimerShapeRecovery
import all BRW.SimplifiedDimerRankedPartition
import all BRW.SimplifiedDimerShapeCodes
import all BRW.SimplifiedDimerLayout
import all BRW.SimplifiedDimerEndpointSupport
import all BRW.SimplifiedDimerEndpointProbability
import all BRW.SimplifiedDimerEndpointLayout
import all BRW.SimplifiedDimerNativePartition
import all BRW.SimplifiedDimerJoinProbability
import all BRW.SimplifiedDimerFiniteExchange
import all BRW.SimplifiedDimerTreeRejoin
import all BRW.SimplifiedDimerTreeEntrance
import all BRW.SimplifiedDimerRankedJoin
import all BRW.SimplifiedDimerJoinedTree
import all BRW.SimplifiedDimerRankedCut
import all BRW.SimplifiedDimerCutInverse
import all BRW.SimplifiedDimerTreeBranches
import all BRW.SimplifiedDimerOutgoing
import all BRW.SimplifiedDimerTreeShape
import all BRW.SimplifiedDimerForestProbability
import all BRW.SimplifiedDimerEndpointExchange
import all BRW.SimplifiedDimerForestPairLaw
import all BRW.SimplifiedDimerGraphPairing
import all BRW.SimplifiedLocalRecords
import all BRW.SimplifiedDimerWindowOwners
import all BRW.SimplifiedDimerWindowPorts
import all BRW.SimplifiedDimerCutRadius
import all BRW.SimplifiedRealRadius
import all BRW.SimplifiedDimerWindowMarks
import all BRW.SimplifiedDimerMarkReadout
import all BRW.SimplifiedDimerCutReadout
import all BRW.SimplifiedDimerLocalCuts
import all BRW.SimplifiedDimerWindowIntegral
import all BRW.SimplifiedDimerPublicProbes
import all BRW.SimplifiedDimerPublicSigma
import all BRW.SimplifiedDimerBoundaryWindow
import all BRW.SimplifiedDimerBoundaryAverage
import all BRW.SimplifiedDimerCutMeasures
import all BRW.MergedObservation
import all BRW.MergedTransfer
import all BRW.MergedNamedEdges
import all BRW.SimplifiedDimerChartTopology
import all BRW.SimplifiedDimerChartInventory
import all BRW.SimplifiedDimerChartPairing
import all BRW.SimplifiedDimerAddressMarks
import all BRW.SimplifiedDimerActualExitRows
import all BRW.SimplifiedDimerEndpointWindow
import all BRW.SimplifiedDimerIncidenceRows
import all BRW.SimplifiedDimerCutAddresses
import all BRW.SimplifiedDimerNativeExchange
import all BRW.SimplifiedDimerAddressLaw
import all BRW.SimplifiedDimerAddressPartition
import all BRW.SimplifiedDimerForestSupport
import all BRW.SimplifiedDimerForestCharts
import all BRW.SimplifiedDimerForestPaths
import all BRW.SimplifiedDimerForestTopology
import all BRW.SimplifiedDimerForestAssembly
import all BRW.SimplifiedDimerForestInventory
import all BRW.SimplifiedDimerForestReconstruction
import all BRW.SimplifiedDimerForestPartition
import all BRW.SimplifiedDimerChartNames
import all BRW.SimplifiedDimerMarkedPairLaw
import all BRW.SimplifiedDimerMarkedCutSums
import all BRW.SimplifiedDimerAnnularExchange
import all BRW.SimplifiedDimerAddressExchange
import all BRW.SimplifiedDimerAddressCutReadout
import all BRW.SimplifiedDimerParticleSides
import all BRW.SimplifiedDimerWindowIdentification
import all BRW.SimplifiedDimerEndpointEdgeReader
import all BRW.SimplifiedDimerEndpointCutSlots
import all BRW.SimplifiedDimerCutWindowSum
import all BRW.SimplifiedDimerBoundaryLimit
import all BRW.SimplifiedDimerLocalExchange
import all BRW.SimplifiedDimerExchangeLimit
import all BRW.SimplifiedDimerRayIntegral
import all BRW.SimplifiedDimerRayMeasures
import all BRW.SimplifiedDimerPublicCutMass
import all BRW.SimplifiedDimerRayProbes
import all BRW.SimplifiedDimerPublicIncidences
import all BRW.SimplifiedDimerEndpointProbes
import all BRW.SimplifiedDimerCutoffComparison
import all BRW.SimplifiedDimerCylinderExchange
import all BRW.SimplifiedDimerRayExchange
import all BRW.MergedConditionalExchange
import all BRW.MergedGammaFlux
import all BRW.MergedFreeRay
import all BRW.MergedOccurs
import all BRW.MergedFiniteSides
import all BRW.MergedReindex
import all BRW.MergedIntensity
import all BRW.MergedGammaSegment
import all BRW.MergedUniformMark
import all BRW.MergedUniformField
import all BRW.SimplifiedContacts
import all BRW.MergedContacts
import all BRW.MergedContactIdentity
import all BRW.MergedBoundary
import all BRW.MergedBlocks
import all BRW.MergedContactSums
import all BRW.MergedContactKernel
import all BRW.MergedContactCutoff
import all BRW.MergedDisplacementLaw
import all BRW.MergedContactMean
import all BRW.MergedContactBlock
import all BRW.MergedContactCeil
import all BRW.MergedContactTight
import all BRW.MergedDivergence
import all BRW.MergedSeries
import all BRW.MergedUniformTrials
import all BRW.MergedUniformBoundary
import all BRW.MergedSuccessBlock
import all BRW.MergedBlockGrowth
import all BRW.MergedBlockFatou
import all BRW.MergedRecurrence
import all BRW.MergedMain
import all BRW.SimplifiedResistanceLaw
import all BRW.MergedTraceProjection
import all BRW.MergedTraceContraction
import all BRW.MergedTraceWitness
import all Solution
import all BRW.AuditRound08
import all BRW.AuditRound09
import all BRW.AuditRound10
import all BRW.AuditImportProbe
import all BRW.AuditNewPaper
import all BRW.AuditRound05
import all BRW.AuditRound06
import all BRW.AuditRound07
import all BRW.AuditRound11
import all BRW.KilledHittingLaw
import all BRW.AuditRound12
import all BRW.AuditRound13
import all BRW.AuditRound14
import all BRW.AxiomAudit
import all BRW.CompletionReweight
import all BRW.MainOfLiterature
import all BRW.SimplifiedSmallRadius
import all BRW.SimplifiedMeanResistance
import all BRW.FinalAudit
import all BRW.FiveConditionalAudit
import all BRW.MergedConnected
import all BRW.MergedGraphBall
import all BRW.MergedNamedBall
import all BRW.MergedActiveBall
import all BRW.MergedMatchingPolynomial
import all BRW.MergedAllOpposite
import all BRW.MergedAnnulusLayer
import all BRW.MergedAnnulusTranslation
import all BRW.MergedGreen
import all BRW.MergedSetVisits
import all BRW.MergedSetPotential
import all BRW.MergedCapacityGreen
import all BRW.MergedHeatShort
import all BRW.MergedHeatBands
import all BRW.MergedPowerTail
import all BRW.MergedGreenSplit
import all BRW.MergedHeatLong
import all BRW.MergedGreenTimeUpper
import all BRW.MergedAnnulusMass
import all BRW.MergedScheduleTail
import all BRW.MergedTypicalSchedules
import all BRW.MergedScheduleParity
import all BRW.MergedScheduleEvent
import all LatticeProb.Walk.LocalLimitTheorem.Character
import all LatticeProb.Walk.LocalLimitTheorem.Fourier
import all LatticeProb.Walk.LocalLimitTheorem.LocalCLT
import all LatticeProb.Walk.LocalLimitTheorem.FourierRec
import all LatticeProb.Walk.GreenAndPotential.LineKernel
import all LatticeProb.Walk.GreenAndPotential.ContinuousHeat
import all LatticeProb.Walk.GreenAndPotential.LineKernelGauss
import all LatticeProb.Walk.GreenAndPotential.LineKernelLocalLimit
import all LatticeProb.Walk.GreenAndPotential.ContinuousHeatGauss
import all LatticeProb.Walk.GreenAndPotential.GaussTimeIntegral
import all LatticeProb.Walk.LocalLimitTheorem.PairedFourier
import all LatticeProb.Walk.LocalLimitTheorem.PairedMultiplier
import all LatticeProb.Walk.LocalLimitTheorem.PairedMultiplierOff
import all LatticeProb.Walk.LocalLimitTheorem.PairedOffIntegral
import all LatticeProb.Walk.LocalLimitTheorem.PairedGaussMoments
import all LatticeProb.Walk.LocalLimitTheorem.PairedLocalCLT
import all BRW.MergedHeatOne
import all BRW.MergedScheduleProduct
import all BRW.MergedScheduleHeat
import all BRW.MergedParityTimes
import all BRW.MergedGreenTimeLower
import all BRW.MergedAnnulusRatio
import all BRW.MergedRouteGeometry
import all BRW.MergedSteps
import all BRW.MergedAxisWalk
import all BRW.MergedBands
import all BRW.MergedBinary
import all BRW.MergedPairing
import all BRW.MergedBoundedTests
import all BRW.MergedOrderedTree
import all BRW.MergedWordDistance
import all BRW.MergedRootComponent
import all BRW.MergedBushComponent
import all BRW.MergedBushDistance
import all BRW.MergedBushLaw
import all BRW.MergedBushIndependence
import all BRW.MergedCapacityVisit
import all BRW.MergedCapacityStep
import all BRW.MergedCapacityRatio
import all BRW.MergedCapacityConvolution
import all BRW.MergedMovingSum
import all BRW.MergedCapacityPotential
import all BRW.MergedCapacityDomination
import all BRW.MergedCapacityResolvent
import all BRW.MergedCapacityCount
import all BRW.MergedCapacityDecay
import all BRW.MergedCapacity
import all BRW.MergedSetMoment
import all BRW.MergedWalkStop
import all BRW.MergedGreenEntry
import all BRW.MergedStoppingLine
import all BRW.MergedOuterCube
import all BRW.MergedCubeLower
import all BRW.MergedCubeBounds
import all BRW.MergedCapacityBall
import all BRW.MergedExteriorGreen
import all BRW.MergedExteriorGradient
import all BRW.MergedHeatStep
import all BRW.MergedExteriorMean
import all BRW.MergedExteriorDual
import all BRW.MergedExteriorBand
import all BRW.MergedExteriorMask
import all BRW.MergedExteriorDifferences
import all BRW.MergedExteriorUpperError
import all BRW.MergedExteriorUpper
import all BRW.MergedLowTime
import all BRW.MergedLowRows
import all BRW.MergedLowSecond
import all BRW.MergedLowHit
import all BRW.MergedExteriorDefect
import all BRW.MergedExteriorInner
import all BRW.MergedExteriorCorrection
import all BRW.MergedExteriorCoefficient
import all BRW.MergedExteriorPoisson
import all BRW.MergedExteriorBarrier
import all BRW.MergedExteriorLowerTest
import all BRW.MergedExteriorLower
import all BRW.MergedExteriorComparison
import all BRW.MergedCapacityUniform
import all BRW.MergedColonyTree
import all BRW.MergedColonyRay
import all BRW.MergedColonyComponent
import all BRW.MergedNonzeroGap
import all BRW.MergedColonyDensity
import all BRW.MergedConditionalVisits
import all BRW.MergedGenealogy
import all BRW.MergedConditioning
import all BRW.MergedFirstStep
import all BRW.MergedFiniteExit
import all BRW.MergedFiniteCapacity
import all BRW.MergedCurrentPairing
import all BRW.MergedCutInequality
import all BRW.MergedCylinderLimit
import all BRW.MergedDeletion
import all BRW.MergedDirectProjection
import all BRW.MergedEndpoint
import all BRW.MergedExhaustion
import all BRW.MergedForestCuts
import all BRW.MergedForestGraph
import all BRW.MergedForestJoin
import all BRW.MergedTreePath
import all BRW.MergedFiniteResistance
import all BRW.MergedForestExchange
import all BRW.MergedForestPath
import all BRW.MergedForestLaw
import all BRW.MergedFiniteExpansion
import all BRW.MergedTreeInclusion
import all BRW.MergedTreeTilt
import all BRW.MergedTreeComparison
import all BRW.MergedInducedNetwork
import all BRW.MergedTreeWindowLaw
import all BRW.MergedForestApproximation
import all BRW.MergedForestEvent
import all BRW.MergedFreeForestSupport
import all BRW.MergedFreeForestLimit
import all BRW.MergedSpineAtoms
import all BRW.MergedSpineAverage
import all BRW.MergedFullExchange
import all BRW.MergedGammaConnected
import all BRW.MergedSurvival
import all BRW.MergedGenerating
import all BRW.MergedSpineCylinder
import all BRW.MergedLocalLimit
import all BRW.MergedGenealogyEvents
import all BRW.MergedGenealogyTV
import all BRW.MergedGraphRay
import all BRW.MergedHalfMark
import all BRW.MergedHeatMoment
import all BRW.MergedHeatTail
import all BRW.MergedHeatHalves
import all BRW.MergedScheduleUpper
import all BRW.MergedHeatGaussian
import all BRW.MergedHoleChoices
import all BRW.MergedNeighbourPairs
import all BRW.MergedParity
import all BRW.MergedInfiniteMean
import all BRW.MergedRouteWalk
import all BRW.MergedWalkTime
import all BRW.MergedWalkJoin
import all BRW.MergedInfiniteWalk
import all BRW.MergedInventoryProduct
import all BRW.MergedLatticeBoxes
import all BRW.MergedLeafWeight
import all BRW.MergedThinTrace
import all BRW.MergedQuadratic
import all BRW.MergedSpineSteps
import all BRW.MergedLineTrace
import all BRW.MergedLocalTruncation
import all BRW.MergedLocalBounds
import all BRW.MergedLocalSums
import all BRW.MergedLowBudget
import all BRW.MergedLowWeights
import all BRW.MergedLowDivergence
import all BRW.MergedLowSplit
import all BRW.MergedLowField
import all BRW.MergedLowLower
import all BRW.MergedLowOrdinary
import all BRW.MergedLowTrial
import all BRW.MergedLowTight
import all BRW.MergedLowSeries
import all BRW.MergedLowTrials
import all BRW.MergedMatching
import all BRW.MergedMixture
import all BRW.MergedNamedStars
import all BRW.MergedWalkPotential
import all BRW.MergedWalkExcessive
import all BRW.MergedWalkMaximum
import all BRW.MergedWalkSquare
import all BRW.MergedWalkClip
import all BRW.MergedWalkTests
import all BRW.MergedWalkTraceEdges
import all BRW.MergedWalkTraceKernel
import all BRW.MergedWalkTraceRecurrence
import all BRW.MergedReturnDichotomy
import all BRW.MergedNetworkTraceRecurrence
import all BRW.MergedOutward
import all BRW.MergedParticleRecurrence
import all BRW.MergedPath
import all BRW.MergedPathMean
import all BRW.MergedPoint
import all BRW.MergedPrefixWeight
import all BRW.MergedRare
import all BRW.MergedRouteOnce
import all BRW.MergedRouteInterior
import all BRW.MergedRouteRange
import all BRW.MergedRouteSums
import all BRW.MergedVerifier
import all BRW.MergedRoutes
import all BRW.MergedScaleMass
import all BRW.MergedScalePairs
import all BRW.MergedScaleIndicator
import all BRW.MergedScaleCounts
import all BRW.MergedSchedulePaths
import all BRW.MergedScheduleCounts
import all BRW.MergedShellPowers
import all BRW.MergedSideProbes
import all BRW.MergedSideSelection
import all BRW.MergedSideConditional
import all BRW.MergedSideMoment
import all BRW.MergedSpatialEnergy
import all BRW.MergedStarJoint
import all BRW.MergedStrictEnergy
import all BRW.MergedSurvivalBound
import all BRW.MergedTriangle
import all BRW.MergedTrueLabels
import all BRW.MergedUniformSpanningForest
import all BRW.MergedWalkMoment
import all BRW.ObservationInvariance
import all BRW.RecurrenceIndependentColors
import all BRW.RecurrenceAxiomAudit
import all BRW.RecurrenceColonyPrefixDensity
import all BRW.UnorderedPairs
import all BRW.Section3Audit
import all BRW.StatementPrint
import all BRW.StmtNew
import all BRW.UnitEdgeTest

/-! Generated by lean/tools/merged_audit.py from docs/MERGED-MAP.md.
Each reference must resolve, with its complete type and allowed dependencies. -/

set_option pp.funBinderTypes true
#check @BRW.main_merged
#print axioms BRW.main_merged
#check @BRW.Construction.main_merged
#print axioms BRW.Construction.main_merged
#check @BRW.Palomar.sampleLaw_eq
#print axioms BRW.Palomar.sampleLaw_eq
#check @BRW.Palomar.returnProb_eq
#print axioms BRW.Palomar.returnProb_eq
#check @BRW.Merged.firstReturn
#print axioms BRW.Merged.firstReturn
#check @BRW.Merged.trace_dichotomy
#print axioms BRW.Merged.trace_dichotomy
#check @BRW.Merged.Network.flux_eq
#print axioms BRW.Merged.Network.flux_eq
#check @BRW.Merged.Network.unitFlow_iff_flux
#print axioms BRW.Merged.Network.unitFlow_iff_flux
#check @BRW.flow_merged
#print axioms BRW.flow_merged
#check @BRW.Construction.flow_merged
#print axioms BRW.Construction.flow_merged
#check @BRW.Palomar.onEdges_eq
#print axioms BRW.Palomar.onEdges_eq
#check @BRW.Palomar.unitFlow_at_edges
#print axioms BRW.Palomar.unitFlow_at_edges
#check @BRW.Palomar.unitFlow_iff
#print axioms BRW.Palomar.unitFlow_iff
#check @BRW.Palomar.energy_eq
#print axioms BRW.Palomar.energy_eq
#check @BRW.Palomar.resistance_eq
#print axioms BRW.Palomar.resistance_eq
#check @BRW.Merged.OnTrace.measurable_bonds
#print axioms BRW.Merged.OnTrace.measurable_bonds
#check @BRW.Merged.OnTrace.energy_measurable
#print axioms BRW.Merged.OnTrace.energy_measurable
#check @BRW.Merged.OnTrace.trace_only
#print axioms BRW.Merged.OnTrace.trace_only
#check @BRW.Merged.random_flow
#print axioms BRW.Merged.random_flow
#check @BRW.Merged.IsRandomUnit
#print axioms BRW.Merged.IsRandomUnit
#check @BRW.Merged.restrict_energy
#print axioms BRW.Merged.restrict_energy
#check @BRW.Merged.mean_resistance
#print axioms BRW.Merged.mean_resistance
#check @BRW.Merged.Network.connected_flow_criterion
#print axioms BRW.Merged.Network.connected_flow_criterion
#check @BRW.Merged.Network.resistance_eq
#print axioms BRW.Merged.Network.resistance_eq
#check @BRW.Merged.Network.optimal_unit
#print axioms BRW.Merged.Network.optimal_unit
#check @BRW.Merged.Network.optimal_energy
#print axioms BRW.Merged.Network.optimal_energy
#check @BRW.Merged.Markov.return_one_iff
#print axioms BRW.Merged.Markov.return_one_iff
#check @BRW.Merged.Heat.gaussian_by_halves
#print axioms BRW.Merged.Heat.gaussian_by_halves
#check @BRW.Merged.Heat.green_from_bands
#print axioms BRW.Merged.Heat.green_from_bands
#check @BRW.Merged.Heat.green_from_times
#print axioms BRW.Merged.Heat.green_from_times
#check @BRW.Merged.green_two_sided
#print axioms BRW.Merged.green_two_sided
#check @BRW.Merged.green_convolution
#print axioms BRW.Merged.green_convolution
#check @BRW.meanOccupation
#print axioms BRW.meanOccupation
#check @BRW.finite_particles_at_all_sites
#print axioms BRW.finite_particles_at_all_sites
#check @BRW.Merged.finite_boxes_and_escape
#print axioms BRW.Merged.finite_boxes_and_escape
#check @BRW.Merged.endpoint_atom
#print axioms BRW.Merged.endpoint_atom
#check @BRW.Merged.ordinary_atom
#print axioms BRW.Merged.ordinary_atom
#check @BRW.Simplified.realLocalRecord_totalVariation
#print axioms BRW.Simplified.realLocalRecord_totalVariation
#check @BRW.Simplified.fullLocalRecord_totalVariation
#print axioms BRW.Simplified.fullLocalRecord_totalVariation
#check @BRW.Simplified.allRadius_boxCount_uniformIntegrable
#print axioms BRW.Simplified.allRadius_boxCount_uniformIntegrable
#check @BRW.Simplified.allRadius_spineTail_mean
#print axioms BRW.Simplified.allRadius_spineTail_mean
#check @BRW.Merged.prefix_density
#print axioms BRW.Merged.prefix_density
#check @BRW.Merged.signed_prefix
#print axioms BRW.Merged.signed_prefix
#check @BRW.Merged.density_L1
#print axioms BRW.Merged.density_L1
#check @BRW.Merged.Star.cutEquiv
#print axioms BRW.Merged.Star.cutEquiv
#check @BRW.Merged.Star.slot_mass
#print axioms BRW.Merged.Star.slot_mass
#check @BRW.Merged.Star.leafweight
#print axioms BRW.Merged.Star.leafweight
#check @BRW.Simplified.reversePrefix_inverse
#print axioms BRW.Simplified.reversePrefix_inverse
#check @BRW.Simplified.reversePrefix_weight
#print axioms BRW.Simplified.reversePrefix_weight
#check @BRW.Shearer.bondLaw_contains
#print axioms BRW.Shearer.bondLaw_contains
#check @BRW.Shearer.bondLaw_matching
#print axioms BRW.Shearer.bondLaw_matching
#check @BRW.Merged.Star.added_probability
#print axioms BRW.Merged.Star.added_probability
#check @BRW.Shearer.conditionedLaw_good
#print axioms BRW.Shearer.conditionedLaw_good
#check @BRW.Merged.Star.count_bound
#print axioms BRW.Merged.Star.count_bound
#check @BRW.Merged.Star.projected_mass
#print axioms BRW.Merged.Star.projected_mass
#check @BRW.Merged.Star.observed_trace
#print axioms BRW.Merged.Star.observed_trace
#check @BRW.Merged.Star.pairlaw
#print axioms BRW.Merged.Star.pairlaw
#check @BRW.Merged.Star.outward_pairlaw
#print axioms BRW.Merged.Star.outward_pairlaw
#check @BRW.Simplified.vacant_path_forest_pairlaw
#print axioms BRW.Simplified.vacant_path_forest_pairlaw
#check @BRW.Simplified.two_sided_pairlaw
#print axioms BRW.Simplified.two_sided_pairlaw
#check @BRW.Simplified.named_facing_pairlaw
#print axioms BRW.Simplified.named_facing_pairlaw
#check @BRW.Merged.Star.endpoint_exchange
#print axioms BRW.Merged.Star.endpoint_exchange
#check @BRW.Merged.Star.outward_exchange
#print axioms BRW.Merged.Star.outward_exchange
#check @BRW.Merged.Star.exchange
#print axioms BRW.Merged.Star.exchange
#check @BRW.Cut.exchange_visits
#print axioms BRW.Cut.exchange_visits
#check @BRW.Merged.Star.endpoint_exchange_on
#print axioms BRW.Merged.Star.endpoint_exchange_on
#check @BRW.Merged.Star.conditional_endpoint_exchange
#print axioms BRW.Merged.Star.conditional_endpoint_exchange
#check @BRW.Merged.Star.finite_exchange
#print axioms BRW.Merged.Star.finite_exchange
#check @BRW.Merged.Ports.local_exchange
#print axioms BRW.Merged.Ports.local_exchange
#check @BRW.Merged.Star.occurrence_probability
#print axioms BRW.Merged.Star.occurrence_probability
#check @BRW.Merged.Star.endpoint_conditional
#print axioms BRW.Merged.Star.endpoint_conditional
#check @BRW.Merged.Star.posterior_formula
#print axioms BRW.Merged.Star.posterior_formula
#check @BRW.Merged.Star.conditional_law
#print axioms BRW.Merged.Star.conditional_law
#check @BRW.Merged.Star.Regular.event_mass
#print axioms BRW.Merged.Star.Regular.event_mass
#check @BRW.Merged.Star.Regular.occurs
#print axioms BRW.Merged.Star.Regular.occurs
#check @BRW.Merged.Star.Regular.joint_eq
#print axioms BRW.Merged.Star.Regular.joint_eq
#check @BRW.Merged.Star.Regular.no_edge
#print axioms BRW.Merged.Star.Regular.no_edge
#check @BRW.Merged.Star.Regular.mean_eq
#print axioms BRW.Merged.Star.Regular.mean_eq
#check @BRW.Merged.Star.Regular.flux_le
#print axioms BRW.Merged.Star.Regular.flux_le
#check @BRW.Merged.Star.Spine.interval
#print axioms BRW.Merged.Star.Spine.interval
#check @BRW.Merged.Star.Spine.flux_le
#print axioms BRW.Merged.Star.Spine.flux_le
#check @BRW.Merged.Network.segment
#print axioms BRW.Merged.Network.segment
#check @BRW.Merged.Star.Regular.segment
#print axioms BRW.Merged.Star.Regular.segment
#check @BRW.Merged.Regular.segment
#print axioms BRW.Merged.Regular.segment
#check @BRW.Merged.Network.pairing
#print axioms BRW.Merged.Network.pairing
#check @BRW.Merged.Star.Regular.middle
#print axioms BRW.Merged.Star.Regular.middle
#check @BRW.Merged.Star.intensity_eq
#print axioms BRW.Merged.Star.intensity_eq
#check @BRW.Merged.Star.Spine.reindex
#print axioms BRW.Merged.Star.Spine.reindex
#check @BRW.Ord.survival_radius
#print axioms BRW.Ord.survival_radius
#check @BRW.Merged.Tree.survival_quadratic
#print axioms BRW.Merged.Tree.survival_quadratic
#check @BRW.Merged.Tree.inverse_survival_step
#print axioms BRW.Merged.Tree.inverse_survival_step
#check @BRW.Ord.cube_hit_mass
#print axioms BRW.Ord.cube_hit_mass
#check @BRW.Merged.Star.endpoint_energy
#print axioms BRW.Merged.Star.endpoint_energy
#check @BRW.Merged.Star.segment_energy
#print axioms BRW.Merged.Star.segment_energy
#check @BRW.Merged.Star.strict_energy
#print axioms BRW.Merged.Star.strict_energy
#check @BRW.Merged.Star.strict_comparison
#print axioms BRW.Merged.Star.strict_comparison
#check @BRW.Merged.Star.segment_comparison
#print axioms BRW.Merged.Star.segment_comparison
#check @BRW.Merged.Star.segment_fatou
#print axioms BRW.Merged.Star.segment_fatou
#check @BRW.Merged.Star.annular_limit
#print axioms BRW.Merged.Star.annular_limit
#check @BRW.Merged.Star.remove_radius
#print axioms BRW.Merged.Star.remove_radius
#check @BRW.Simplified.starCut_of_visits
#print axioms BRW.Simplified.starCut_of_visits
#check @BRW.Merged.direct_cs
#print axioms BRW.Merged.direct_cs
#check @BRW.Merged.projected_unit
#print axioms BRW.Merged.projected_unit
#check @BRW.Simplified.projected_bond_current
#print axioms BRW.Simplified.projected_bond_current
#check @BRW.Simplified.shiftHeight
#print axioms BRW.Simplified.shiftHeight
#check @BRW.Simplified.shiftLaw
#print axioms BRW.Simplified.shiftLaw
#check @BRW.Simplified.shiftedSite
#print axioms BRW.Simplified.shiftedSite
#check @BRW.Simplified.displacedStep
#print axioms BRW.Simplified.displacedStep
#check @BRW.Simplified.displacedStep_eq_signed_route
#print axioms BRW.Simplified.displacedStep_eq_signed_route
#check @BRW.Simplified.meanRoutedCrossing_le_use
#print axioms BRW.Simplified.meanRoutedCrossing_le_use
#check @BRW.Simplified.routeUse_row
#print axioms BRW.Simplified.routeUse_row
#check @BRW.Merged.route_support
#print axioms BRW.Merged.route_support
#check @BRW.Merged.column_bound
#print axioms BRW.Merged.column_bound
#check @BRW.Simplified.routeUse_column_of_draw
#print axioms BRW.Simplified.routeUse_column_of_draw
#check @BRW.Simplified.conditionalSpineFlow_eq_displacedCurrent
#print axioms BRW.Simplified.conditionalSpineFlow_eq_displacedCurrent
#check @BRW.Merged.displaced_bound
#print axioms BRW.Merged.displaced_bound
#check @BRW.Merged.total_routed_cost_ae
#print axioms BRW.Merged.total_routed_cost_ae
#check @BRW.Merged.point_visits
#print axioms BRW.Merged.point_visits
#check @BRW.Ord.visits_second
#print axioms BRW.Ord.visits_second
#check @BRW.Ord.point_hit
#print axioms BRW.Ord.point_hit
#check @BRW.Ord.green_square_le
#print axioms BRW.Ord.green_square_le
#check @BRW.Simplified.MissingBondTail
#print axioms BRW.Simplified.MissingBondTail
#check @BRW.Simplified.missingBondTail
#print axioms BRW.Simplified.missingBondTail
#check @BRW.Simplified.forestHoleTail
#print axioms BRW.Simplified.forestHoleTail
#check @BRW.Simplified.missingBondTail_of_forest
#print axioms BRW.Simplified.missingBondTail_of_forest
#check @BRW.Simplified.bondHit_lower
#print axioms BRW.Simplified.bondHit_lower
#check @BRW.Simplified.oneTree_round
#print axioms BRW.Simplified.oneTree_round
#check @BRW.Merged.energy_in_shell
#print axioms BRW.Merged.energy_in_shell
#check @BRW.Merged.shell_balance
#print axioms BRW.Merged.shell_balance
#check @BRW.Merged.shell_large
#print axioms BRW.Merged.shell_large
#check @BRW.Merged.scale_absorb
#print axioms BRW.Merged.scale_absorb
#check @BRW.Merged.shell_small
#print axioms BRW.Merged.shell_small
#check @BRW.Simplified.shell_energy_scale_parts
#print axioms BRW.Simplified.shell_energy_scale_parts
#check @BRW.Merged.walk_moments
#print axioms BRW.Merged.walk_moments
#check @BRW.Simplified.spineVisitTail_moment
#print axioms BRW.Simplified.spineVisitTail_moment
#check @BRW.Merged.conditional_visits
#print axioms BRW.Merged.conditional_visits
#check @BRW.Merged.integrable_joint_visits
#print axioms BRW.Merged.integrable_joint_visits
#check @BRW.Merged.gammaNet
#print axioms BRW.Merged.gammaNet
#check @BRW.Merged.transfer
#print axioms BRW.Merged.transfer
#check @BRW.Merged.transfer_ae
#print axioms BRW.Merged.transfer_ae
#check @BRW.Simplified.Dimer.weight
#print axioms BRW.Simplified.Dimer.weight
#check @BRW.Simplified.Dimer.rootedWeight_configuration_sum
#print axioms BRW.Simplified.Dimer.rootedWeight_configuration_sum
#check @BRW.Simplified.Dimer.rootedWeight_eq
#print axioms BRW.Simplified.Dimer.rootedWeight_eq
#check @BRW.Simplified.Dimer.rootedWeight_le_factorial
#print axioms BRW.Simplified.Dimer.rootedWeight_le_factorial
#check @BRW.Simplified.Dimer.coefficients
#print axioms BRW.Simplified.Dimer.coefficients
#check @BRW.Simplified.Dimer.coefficients_of_entrance
#print axioms BRW.Simplified.Dimer.coefficients_of_entrance
#check @BRW.Simplified.Dimer.coefficients_of_deletion
#print axioms BRW.Simplified.Dimer.coefficients_of_deletion
#check @BRW.Merged.empty_coefficient
#print axioms BRW.Merged.empty_coefficient
#check @BRW.Merged.emptyMass_exact
#print axioms BRW.Merged.emptyMass_exact
#check @BRW.Simplified.Dimer.rooted_deletion
#print axioms BRW.Simplified.Dimer.rooted_deletion
#check @BRW.Simplified.Dimer.exists_rooted_deletion
#print axioms BRW.Simplified.Dimer.exists_rooted_deletion
#check @BRW.Simplified.Dimer.deletion_of_entrance
#print axioms BRW.Simplified.Dimer.deletion_of_entrance
#check @BRW.Simplified.Dimer.infinite_ray_exchange
#print axioms BRW.Simplified.Dimer.infinite_ray_exchange
#check @BRW.Merged.conditional_uniform
#print axioms BRW.Merged.conditional_uniform
#check @BRW.Merged.bond_exchange_ae
#print axioms BRW.Merged.bond_exchange_ae
#check @BRW.Merged.Regular.intensity_formula
#print axioms BRW.Merged.Regular.intensity_formula
#check @BRW.Merged.Ports.product
#print axioms BRW.Merged.Ports.product
#check @BRW.Merged.Ports.marked_shape
#print axioms BRW.Merged.Ports.marked_shape
#check @BRW.Simplified.Dimer.marked_configuration_product
#print axioms BRW.Simplified.Dimer.marked_configuration_product
#check @BRW.Simplified.Dimer.marked_join_ratio
#print axioms BRW.Simplified.Dimer.marked_join_ratio
#check @BRW.Simplified.Dimer.marked_path_forest_pairlaw
#print axioms BRW.Simplified.Dimer.marked_path_forest_pairlaw
#check @BRW.Merged.Uniform.series_diverges
#print axioms BRW.Merged.Uniform.series_diverges
#check @BRW.Merged.Uniform.diverges
#print axioms BRW.Merged.Uniform.diverges
#check @BRW.Merged.Uniform.projected
#print axioms BRW.Merged.Uniform.projected
#check @BRW.Merged.free_boundary_diverges
#print axioms BRW.Merged.free_boundary_diverges
#check @BRW.Merged.contact_costs_diverge
#print axioms BRW.Merged.contact_costs_diverge
#check @BRW.Merged.boundary_le_contacts
#print axioms BRW.Merged.boundary_le_contacts
#check @BRW.Merged.boundary_le_contacts_ae
#print axioms BRW.Merged.boundary_le_contacts_ae
#check @BRW.Merged.count_card
#print axioms BRW.Merged.count_card
#check @BRW.Merged.Contact.real_block_tail
#print axioms BRW.Merged.Contact.real_block_tail
#check @BRW.Merged.Contact.tight
#print axioms BRW.Merged.Contact.tight
#check @BRW.Merged.contacts_in_block_tail
#print axioms BRW.Merged.contacts_in_block_tail
#check @BRW.Simplified.contacts_in_block_nat
#print axioms BRW.Simplified.contacts_in_block_nat
#check @BRW.Simplified.contacts_in_block
#print axioms BRW.Simplified.contacts_in_block
#check @BRW.CriticalOffspring
#print axioms BRW.CriticalOffspring
#check @BRW.centeredSecondMoment
#print axioms BRW.centeredSecondMoment
#check @BRW.Cut.leaf_probability_pos
#print axioms BRW.Cut.leaf_probability_pos
#check @BRW.Colonies.exists_bud_offspring_count
#print axioms BRW.Colonies.exists_bud_offspring_count
#check @BRW.ordinaryLaw_independent
#print axioms BRW.ordinaryLaw_independent
#check @BRW.Merged.Words.is_tree
#print axioms BRW.Merged.Words.is_tree
#check @BRW.Merged.Tree.gf_strict
#print axioms BRW.Merged.Tree.gf_strict
#check @BRW.Merged.Tree.gf_deriv
#print axioms BRW.Merged.Tree.gf_deriv
#check @BRW.Merged.Tree.pgf_above
#print axioms BRW.Merged.Tree.pgf_above
#check @BRW.Merged.Tree.survival_zero
#print axioms BRW.Merged.Tree.survival_zero
#check @BRW.Merged.Tree.survival_succ
#print axioms BRW.Merged.Tree.survival_succ
#check @BRW.Merged.Tree.survival_antitone
#print axioms BRW.Merged.Tree.survival_antitone
#check @BRW.Merged.Tree.survival_limit
#print axioms BRW.Merged.Tree.survival_limit
#check @BRW.Recurrence.ordinaryTree_finite_ae
#print axioms BRW.Recurrence.ordinaryTree_finite_ae
#check @BRW.CriticalOffspring.markedLaw_size
#print axioms BRW.CriticalOffspring.markedLaw_size
#check @BRW.CriticalOffspring.mark_uniform_given_size
#print axioms BRW.CriticalOffspring.mark_uniform_given_size
#check @BRW.ordinaryLaw_sideFields
#print axioms BRW.ordinaryLaw_sideFields
#check @BRW.side_child_ordinaryTree
#print axioms BRW.side_child_ordinaryTree
#check @BRW.existsUnique_bush
#print axioms BRW.existsUnique_bush
#check @BRW.Recurrence.kesten_bushes_finite_ae
#print axioms BRW.Recurrence.kesten_bushes_finite_ae
#check @BRW.Merged.Tree.unique_ray
#print axioms BRW.Merged.Tree.unique_ray
#check @BRW.Merged.Words.Child.depth
#print axioms BRW.Merged.Words.Child.depth
#check @BRW.Merged.Words.length_lower
#print axioms BRW.Merged.Words.length_lower
#check @BRW.Merged.Words.prefix_distance
#print axioms BRW.Merged.Words.prefix_distance
#check @BRW.Merged.Words.signed_adj
#print axioms BRW.Merged.Words.signed_adj
#check @BRW.Merged.Words.across_distance
#print axioms BRW.Merged.Words.across_distance
#check @BRW.Merged.Scale.spine_component
#print axioms BRW.Merged.Scale.spine_component
#check @BRW.Merged.Scale.bush_component
#print axioms BRW.Merged.Scale.bush_component
#check @BRW.Merged.Tree.survival_ratio
#print axioms BRW.Merged.Tree.survival_ratio
#check @BRW.Merged.Tree.conditioned_prefix
#print axioms BRW.Merged.Tree.conditioned_prefix
#check @BRW.Merged.Tree.factor_limit
#print axioms BRW.Merged.Tree.factor_limit
#check @BRW.Merged.Tree.tip_mass
#print axioms BRW.Merged.Tree.tip_mass
#check @BRW.Merged.Tree.kesten_mass
#print axioms BRW.Merged.Tree.kesten_mass
#check @BRW.Merged.Tree.conditioned_limit
#print axioms BRW.Merged.Tree.conditioned_limit
#check @BRW.Merged.Tree.record_eq
#print axioms BRW.Merged.Tree.record_eq
#check @BRW.Merged.Tree.event_le
#print axioms BRW.Merged.Tree.event_le
#check @BRW.Merged.Tree.uniform_error
#print axioms BRW.Merged.Tree.uniform_error
#check @BRW.Merged.Tree.survival_totalVariation
#print axioms BRW.Merged.Tree.survival_totalVariation
#check @BRW.edgeSteps_independent
#print axioms BRW.edgeSteps_independent
#check @BRW.edgeStep_mass
#print axioms BRW.edgeStep_mass
#check @BRW.position_child
#print axioms BRW.position_child
#check @BRW.Merged.spine_marginal
#print axioms BRW.Merged.spine_marginal
#check @BRW.Merged.spine_directions_law
#print axioms BRW.Merged.spine_directions_law
#check @BRW.Merged.spine_increment
#print axioms BRW.Merged.spine_increment
#check @BRW.Simplified.spine_two_times
#print axioms BRW.Simplified.spine_two_times
#check @BRW.particleLocalTime
#print axioms BRW.particleLocalTime
#check @BRW.spatialTrace
#print axioms BRW.spatialTrace
#check @BRW.traceRoot_reachable
#print axioms BRW.traceRoot_reachable
#check @BRW.Merged.traceNet_step
#print axioms BRW.Merged.traceNet_step
#check @BRW.Merged.firstReturn_eq
#print axioms BRW.Merged.firstReturn_eq
#check @BRW.Merged.measurable_firstReturn
#print axioms BRW.Merged.measurable_firstReturn
#check @BRW.Merged.binaryMass
#print axioms BRW.Merged.binaryMass
#check @BRW.Merged.binary_mean
#print axioms BRW.Merged.binary_mean
#check @BRW.Merged.binary_variance
#print axioms BRW.Merged.binary_variance
#check @BRW.Merged.binary
#print axioms BRW.Merged.binary
#check @BRW.Merged.Thin.line_mem
#print axioms BRW.Merged.Thin.line_mem
#check @BRW.Merged.Thin.line_steps
#print axioms BRW.Merged.Thin.line_steps
#check @BRW.Merged.Thin.volume_mean
#print axioms BRW.Merged.Thin.volume_mean
#check @BRW.Merged.Thin.ramp_test
#print axioms BRW.Merged.Thin.ramp_test
#check @BRW.Merged.Thin.transient_growth
#print axioms BRW.Merged.Thin.transient_growth
#check @BRW.Merged.Thin.line_recurrent
#print axioms BRW.Merged.Thin.line_recurrent
#check @BRW.Merged.rare_branching
#print axioms BRW.Merged.rare_branching
#check @BRW.Merged.Network
#print axioms BRW.Merged.Network
#check @BRW.Merged.Network.step
#print axioms BRW.Merged.Network.step
#check @BRW.Merged.Network.step_integral
#print axioms BRW.Merged.Network.step_integral
#check @BRW.Merged.traceNet
#print axioms BRW.Merged.traceNet
#check @BRW.Merged.traceInfResistance
#print axioms BRW.Merged.traceInfResistance
#check @BRW.Merged.measurable_traceInfResistance
#print axioms BRW.Merged.measurable_traceInfResistance
#check @BRW.Merged.Network.same_iff
#print axioms BRW.Merged.Network.same_iff
#check @BRW.Merged.Network.same_graph
#print axioms BRW.Merged.Network.same_graph
#check @BRW.Merged.Network.SimpleLabels
#print axioms BRW.Merged.Network.SimpleLabels
#check @BRW.Merged.Network.Forest.labels
#print axioms BRW.Merged.Network.Forest.labels
#check @BRW.Merged.Network.SimpleLabels.erase
#print axioms BRW.Merged.Network.SimpleLabels.erase
#check @BRW.Merged.Network.forest_iff
#print axioms BRW.Merged.Network.forest_iff
#check @BRW.Merged.Network.tree_iff
#print axioms BRW.Merged.Network.tree_iff
#check @BRW.Merged.Network.Tree.path_iff
#print axioms BRW.Merged.Network.Tree.path_iff
#check @BRW.Merged.Network.Tree.unique_path
#print axioms BRW.Merged.Network.Tree.unique_path
#check @BRW.Merged.Network.Tree.edge_side
#print axioms BRW.Merged.Network.Tree.edge_side
#check @BRW.Merged.Network.Tree.cut
#print axioms BRW.Merged.Network.Tree.cut
#check @BRW.Merged.Network.Separates.join
#print axioms BRW.Merged.Network.Separates.join
#check @BRW.Merged.Network.rejoin_sum
#print axioms BRW.Merged.Network.rejoin_sum
#check @BRW.Merged.Network.forest_exchange
#print axioms BRW.Merged.Network.forest_exchange
#check @BRW.Merged.Network.kirchhoff
#print axioms BRW.Merged.Network.kirchhoff
#check @BRW.Merged.Network.kirchhoff_count
#print axioms BRW.Merged.Network.kirchhoff_count
#check @BRW.Merged.Network.resistance_eq_mean_cost
#print axioms BRW.Merged.Network.resistance_eq_mean_cost
#check @BRW.Merged.Network.trees_nonempty
#print axioms BRW.Merged.Network.trees_nonempty
#check @BRW.Merged.Network.treeTotal_pos
#print axioms BRW.Merged.Network.treeTotal_pos
#check @BRW.Merged.Network.treePMF
#print axioms BRW.Merged.Network.treePMF
#check @BRW.Merged.Network.treePMF_uniform
#print axioms BRW.Merged.Network.treePMF_uniform
#check @BRW.Merged.Network.tree_expectation
#print axioms BRW.Merged.Network.tree_expectation
#check @BRW.Merged.Network.expected_cost
#print axioms BRW.Merged.Network.expected_cost
#check @BRW.Merged.Network.expected_uniform_cost
#print axioms BRW.Merged.Network.expected_uniform_cost
#check @BRW.Merged.Network.boundaryLabels
#print axioms BRW.Merged.Network.boundaryLabels
#check @BRW.Merged.Network.boundary_card
#print axioms BRW.Merged.Network.boundary_card
#check @BRW.Merged.Network.preimage_card
#print axioms BRW.Merged.Network.preimage_card
#check @BRW.Merged.Network.deleted
#print axioms BRW.Merged.Network.deleted
#check @BRW.Merged.Network.deleted_uniform
#print axioms BRW.Merged.Network.deleted_uniform
#check @BRW.Recurrence.spatial_spine_root_sides_finite_ae
#print axioms BRW.Recurrence.spatial_spine_root_sides_finite_ae
#check @BRW.Merged.Scale.edgeDistance
#print axioms BRW.Merged.Scale.edgeDistance
#check @BRW.Merged.Scale.atScale
#print axioms BRW.Merged.Scale.atScale
#check @BRW.Merged.Scale.atScale_iff
#print axioms BRW.Merged.Scale.atScale_iff
#check @BRW.Merged.Scale.dist_across
#print axioms BRW.Merged.Scale.dist_across
#check @BRW.Merged.Scale.to_spine
#print axioms BRW.Merged.Scale.to_spine
#check @BRW.Merged.Scale.displacement_graph
#print axioms BRW.Merged.Scale.displacement_graph
#check @BRW.Merged.Scale.rootPart_iff
#print axioms BRW.Merged.Scale.rootPart_iff
#check @BRW.Merged.Scale.particles
#print axioms BRW.Merged.Scale.particles
#check @BRW.Merged.Scale.particle_indicator
#print axioms BRW.Merged.Scale.particle_indicator
#check @BRW.Merged.Scale.finite_particles
#print axioms BRW.Merged.Scale.finite_particles
#check @BRW.Merged.Scale.sideSize_card
#print axioms BRW.Merged.Scale.sideSize_card
#check @BRW.Merged.Scale.nearby
#print axioms BRW.Merged.Scale.nearby
#check @BRW.Merged.Scale.pairs_indicator
#print axioms BRW.Merged.Scale.pairs_indicator
#check @BRW.Merged.Scale.finite_nearby
#print axioms BRW.Merged.Scale.finite_nearby
#check @BRW.Merged.Scale.scalePairs_card
#print axioms BRW.Merged.Scale.scalePairs_card
#check @BRW.Merged.Scale.onSide_iff
#print axioms BRW.Merged.Scale.onSide_iff
#check @BRW.Merged.Scale.unique_index
#print axioms BRW.Merged.Scale.unique_index
#check @BRW.Merged.Scale.card_band
#print axioms BRW.Merged.Scale.card_band
#check @BRW.Merged.Scale.sideSize_mean
#print axioms BRW.Merged.Scale.sideSize_mean
#check @BRW.Merged.Scale.displacement
#print axioms BRW.Merged.Scale.displacement
#check @BRW.Merged.Scale.short_probability
#print axioms BRW.Merged.Scale.short_probability
#check @BRW.Merged.Scale.pairs_given_tree
#print axioms BRW.Merged.Scale.pairs_given_tree
#check @BRW.Merged.Scale.pairs_mean
#print axioms BRW.Merged.Scale.pairs_mean
#check @BRW.Merged.Scale.length_bounds
#print axioms BRW.Merged.Scale.length_bounds
#check @BRW.Merged.Scale.mass_lower
#print axioms BRW.Merged.Scale.mass_lower
#check @BRW.Merged.Scale.mass_upper
#print axioms BRW.Merged.Scale.mass_upper
#check @BRW.Merged.Scale.scale_order
#print axioms BRW.Merged.Scale.scale_order
#check @BRW.Merged.Scale.reciprocal_exponents
#print axioms BRW.Merged.Scale.reciprocal_exponents
#check @BRW.CriticalOffspring.mean_extraChildren_at
#print axioms BRW.CriticalOffspring.mean_extraChildren_at
#check @BRW.Merged.depth_lower
#print axioms BRW.Merged.depth_lower
#check @BRW.Merged.infinite_neighbour_mean
#print axioms BRW.Merged.infinite_neighbour_mean
#check @BRW.Merged.Low.window
#print axioms BRW.Merged.Low.window
#check @BRW.Merged.Low.first
#print axioms BRW.Merged.Low.first
#check @BRW.Merged.Low.square_rows
#print axioms BRW.Merged.Low.square_rows
#check @BRW.Merged.Low.cumulative_le
#print axioms BRW.Merged.Low.cumulative_le
#check @BRW.Merged.Low.triangular
#print axioms BRW.Merged.Low.triangular
#check @BRW.Merged.Low.second
#print axioms BRW.Merged.Low.second
#check @BRW.Merged.Low.supported_cs
#print axioms BRW.Merged.Low.supported_cs
#check @BRW.Merged.Low.window_hit
#print axioms BRW.Merged.Low.window_hit
#check @BRW.Merged.Low.uniform_budget
#print axioms BRW.Merged.Low.uniform_budget
#check @BRW.Merged.Low.lower_window
#print axioms BRW.Merged.Low.lower_window
#check @BRW.Merged.Low.diffusive_hit
#print axioms BRW.Merged.Low.diffusive_hit
#check @BRW.Merged.Low.weights_diverge
#print axioms BRW.Merged.Low.weights_diverge
#check @BRW.Merged.Low.divergence
#print axioms BRW.Merged.Low.divergence
#check @BRW.Merged.Low.split
#print axioms BRW.Merged.Low.split
#check @BRW.Merged.Low.input_law
#print axioms BRW.Merged.Low.input_law
#check @BRW.Merged.Low.ray_marginal
#print axioms BRW.Merged.Low.ray_marginal
#check @BRW.Merged.Low.tight_path
#print axioms BRW.Merged.Low.tight_path
#check @BRW.Merged.Low.available_pos
#print axioms BRW.Merged.Low.available_pos
#check @BRW.Merged.Low.reaches_le
#print axioms BRW.Merged.Low.reaches_le
#check @BRW.Merged.Low.trial_le
#print axioms BRW.Merged.Low.trial_le
#check @BRW.Merged.Low.trial_divergence
#print axioms BRW.Merged.Low.trial_divergence
#check @BRW.Merged.Low.infinitely_many
#print axioms BRW.Merged.Low.infinitely_many
#check @BRW.Merged.Low.successful_trials
#print axioms BRW.Merged.Low.successful_trials
#check @BRW.Merged.Low.side_position
#print axioms BRW.Merged.Low.side_position
#check @BRW.Merged.Low.successful_vertex
#print axioms BRW.Merged.Low.successful_vertex
#check @BRW.Merged.Low.particle_recurrence
#print axioms BRW.Merged.Low.particle_recurrence
#check @BRW.Merged.Low.particle_threshold
#print axioms BRW.Merged.Low.particle_threshold
#check @BRW.Merged.WalkTrace.restart
#print axioms BRW.Merged.WalkTrace.restart
#check @BRW.Merged.WalkTrace.hit_average
#print axioms BRW.Merged.WalkTrace.hit_average
#check @BRW.Merged.WalkTrace.hit_mean_limit
#print axioms BRW.Merged.WalkTrace.hit_mean_limit
#check @BRW.Merged.WalkTrace.exists_fades
#print axioms BRW.Merged.WalkTrace.exists_fades
#check @BRW.Merged.WalkTrace.hit_le
#print axioms BRW.Merged.WalkTrace.hit_le
#check @BRW.Merged.WalkTrace.Fades.eventually_small
#print axioms BRW.Merged.WalkTrace.Fades.eventually_small
#check @BRW.Merged.WalkTrace.Excessive.identity
#print axioms BRW.Merged.WalkTrace.Excessive.identity
#check @BRW.Merged.WalkTrace.Excessive.mean
#print axioms BRW.Merged.WalkTrace.Excessive.mean
#check @BRW.Merged.WalkTrace.Fades.capped_excessive
#print axioms BRW.Merged.WalkTrace.Fades.capped_excessive
#check @BRW.Merged.WalkTrace.Fades.large
#print axioms BRW.Merged.WalkTrace.Fades.large
#check @BRW.Merged.WalkTrace.Fades.small
#print axioms BRW.Merged.WalkTrace.Fades.small
#check @BRW.Merged.WalkTrace.Fades.estimate
#print axioms BRW.Merged.WalkTrace.Fades.estimate
#check @BRW.Merged.WalkTrace.Fades.tests
#print axioms BRW.Merged.WalkTrace.Fades.tests
#check @BRW.Merged.Network.away
#print axioms BRW.Merged.Network.away
#check @BRW.Merged.Network.BoundedTests.no_flow
#print axioms BRW.Merged.Network.BoundedTests.no_flow
#check @BRW.Merged.WalkTrace.keys_inj
#print axioms BRW.Merged.WalkTrace.keys_inj
#check @BRW.Merged.WalkTrace.first
#print axioms BRW.Merged.WalkTrace.first
#check @BRW.Merged.WalkTrace.Escapes.incident
#print axioms BRW.Merged.WalkTrace.Escapes.incident
#check @BRW.Merged.WalkTrace.mem_neighbors
#print axioms BRW.Merged.WalkTrace.mem_neighbors
#check @BRW.Merged.WalkTrace.distinct
#print axioms BRW.Merged.WalkTrace.distinct
#check @BRW.Merged.WalkTrace.step
#print axioms BRW.Merged.WalkTrace.step
#check @BRW.Merged.WalkTrace.cost_le
#print axioms BRW.Merged.WalkTrace.cost_le
#check @BRW.Merged.WalkTrace.bounded
#print axioms BRW.Merged.WalkTrace.bounded
#check @BRW.Merged.WalkTrace.Recurrent
#print axioms BRW.Merged.WalkTrace.Recurrent
#check @BRW.Merged.WalkTrace.recurrence
#print axioms BRW.Merged.WalkTrace.recurrence
#check @BRW.Merged.WalkTrace.chain_trace
#print axioms BRW.Merged.WalkTrace.chain_trace
#check @BRW.Merged.WalkTrace.hit_positive
#print axioms BRW.Merged.WalkTrace.hit_positive
#check @BRW.Merged.WalkTrace.network_trace
#print axioms BRW.Merged.WalkTrace.network_trace
#check @BRW.Merged.Network.Expansion.energy
#print axioms BRW.Merged.Network.Expansion.energy
#check @BRW.Merged.Network.Expansion.between
#print axioms BRW.Merged.Network.Expansion.between
#check @BRW.Merged.Network.Expansion.resistance
#print axioms BRW.Merged.Network.Expansion.resistance
#check @BRW.Merged.Network.inclusion
#print axioms BRW.Merged.Network.inclusion
#check @BRW.Merged.Network.edge_inclusion
#print axioms BRW.Merged.Network.edge_inclusion
#check @BRW.Merged.Network.Expansion.edge
#print axioms BRW.Merged.Network.Expansion.edge
#check @BRW.Merged.Network.tilt_forced
#print axioms BRW.Merged.Network.tilt_forced
#check @BRW.Merged.Network.tilt_inclusion
#print axioms BRW.Merged.Network.tilt_inclusion
#check @BRW.Merged.Network.Expansion.inclusion
#print axioms BRW.Merged.Network.Expansion.inclusion
#check @BRW.Merged.Network.induced
#print axioms BRW.Merged.Network.induced
#check @BRW.Merged.Network.expand
#print axioms BRW.Merged.Network.expand
#check @BRW.Merged.UST.pattern
#print axioms BRW.Merged.UST.pattern
#check @BRW.Merged.UST.difference
#print axioms BRW.Merged.UST.difference
#check @BRW.Merged.UST.limit
#print axioms BRW.Merged.UST.limit
#check @BRW.Merged.UST.record
#print axioms BRW.Merged.UST.record
#check @BRW.Merged.UST.probability
#print axioms BRW.Merged.UST.probability
#check @BRW.Merged.UST.uniform
#print axioms BRW.Merged.UST.uniform
#check @BRW.Merged.UST.monotone
#print axioms BRW.Merged.UST.monotone
#check @BRW.Merged.UST.Grows.inclusion
#print axioms BRW.Merged.UST.Grows.inclusion
#check @BRW.Merged.UST.exhaustion_limit
#print axioms BRW.Merged.UST.exhaustion_limit
#check @BRW.Merged.UST.forget_forest
#print axioms BRW.Merged.UST.forget_forest
#check @BRW.Merged.UST.hit_cut
#print axioms BRW.Merged.UST.hit_cut
#check @BRW.Merged.UST.Converges.avoid
#print axioms BRW.Merged.UST.Converges.avoid
#check @BRW.Merged.UST.Converges.forest
#print axioms BRW.Merged.UST.Converges.forest
#check @BRW.Merged.UST.Converges.cross
#print axioms BRW.Merged.UST.Converges.cross
#check @BRW.Merged.UST.SpanningForest
#print axioms BRW.Merged.UST.SpanningForest
#check @BRW.Merged.UST.Converges.support
#print axioms BRW.Merged.UST.Converges.support
#check @BRW.Merged.UST.lattice
#print axioms BRW.Merged.UST.lattice
#check @BRW.Merged.UST.rectangle_connected
#print axioms BRW.Merged.UST.rectangle_connected
#check @BRW.Merged.UST.cubes_grow
#print axioms BRW.Merged.UST.cubes_grow
#check @BRW.Merged.UST.uniformBox
#print axioms BRW.Merged.UST.uniformBox
#check @BRW.Merged.UST.uniform_spanning_forest
#print axioms BRW.Merged.UST.uniform_spanning_forest
#check @BRW.Merged.Network.Pairable
#print axioms BRW.Merged.Network.Pairable
#check @BRW.Merged.Network.inner
#print axioms BRW.Merged.Network.inner
#check @BRW.Merged.Network.energy_sum
#print axioms BRW.Merged.Network.energy_sum
#check @BRW.Merged.Network.energy_inner
#print axioms BRW.Merged.Network.energy_inner
#check @BRW.Merged.Network.finite_pair
#print axioms BRW.Merged.Network.finite_pair
#check @BRW.Merged.Network.weighted_cs
#print axioms BRW.Merged.Network.weighted_cs
#check @BRW.Merged.Network.inner_sq_le
#print axioms BRW.Merged.Network.inner_sq_le
#check @BRW.Merged.Network.supported_pair
#print axioms BRW.Merged.Network.supported_pair
#check @BRW.Merged.Network.current_inner
#print axioms BRW.Merged.Network.current_inner
#check @BRW.Merged.Network.killed_inner
#print axioms BRW.Merged.Network.killed_inner
#check @BRW.Merged.Network.finite_voltage
#print axioms BRW.Merged.Network.finite_voltage
#check @BRW.Merged.Network.sum_by_parts
#print axioms BRW.Merged.Network.sum_by_parts
#check @BRW.Merged.Network.source_limit
#print axioms BRW.Merged.Network.source_limit
#check @BRW.Merged.Network.local_dirichlet_le
#print axioms BRW.Merged.Network.local_dirichlet_le
#check @BRW.Merged.Network.limiting_dirichlet_le
#print axioms BRW.Merged.Network.limiting_dirichlet_le
#check @BRW.Merged.Network.escape_probability
#print axioms BRW.Merged.Network.escape_probability
#check @BRW.Merged.Network.lower_bound
#print axioms BRW.Merged.Network.lower_bound
#check @BRW.Merged.Markov.first_step
#print axioms BRW.Merged.Markov.first_step
#check @BRW.Merged.Network.hitProb_harmonic
#print axioms BRW.Merged.Network.hitProb_harmonic
#check @BRW.Merged.Network.leave_finite
#print axioms BRW.Merged.Network.leave_finite
#check @BRW.Merged.Network.exitsFirst_iff
#print axioms BRW.Merged.Network.exitsFirst_iff
#check @BRW.Merged.Network.killed_source
#print axioms BRW.Merged.Network.killed_source
#check @BRW.Merged.Network.killed_zero
#print axioms BRW.Merged.Network.killed_zero
#check @BRW.Merged.Network.killed_harmonic
#print axioms BRW.Merged.Network.killed_harmonic
#check @BRW.Merged.Network.killed_energy
#print axioms BRW.Merged.Network.killed_energy
#check @BRW.Merged.Network.finiteCapacity_exit
#print axioms BRW.Merged.Network.finiteCapacity_exit
#check @BRW.Merged.Network.finite_capacity_bound
#print axioms BRW.Merged.Network.finite_capacity_bound
#check @BRW.Merged.Network.exists_exhaustion
#print axioms BRW.Merged.Network.exists_exhaustion
#check @BRW.Merged.Network.escape_decreases
#print axioms BRW.Merged.Network.escape_decreases
#check @BRW.Merged.Network.spatial_limit
#print axioms BRW.Merged.Network.spatial_limit
#check @BRW.Merged.Network.killed_limit
#print axioms BRW.Merged.Network.killed_limit
#check @BRW.Merged.Network.normalized_limit
#print axioms BRW.Merged.Network.normalized_limit
#check @BRW.Merged.Network.normalized_energy
#print axioms BRW.Merged.Network.normalized_energy
#check @BRW.Merged.Network.normalized_div
#print axioms BRW.Merged.Network.normalized_div
#check @BRW.Merged.Network.spatialFlow_unit
#print axioms BRW.Merged.Network.spatialFlow_unit
#check @BRW.Merged.Network.energy_limit
#print axioms BRW.Merged.Network.energy_limit
#check @BRW.Merged.Network.spatialFlow_energy
#print axioms BRW.Merged.Network.spatialFlow_energy
#check @BRW.Merged.Network.spatial_flow_criterion
#print axioms BRW.Merged.Network.spatial_flow_criterion
#check @BRW.Merged.Network.Path.unit
#print axioms BRW.Merged.Network.Path.unit
#check @BRW.Merged.Network.path_mean
#print axioms BRW.Merged.Network.path_mean
#check @BRW.Merged.Network.conditional_unit
#print axioms BRW.Merged.Network.conditional_unit
#check @BRW.Merged.Network.UnitFlow.cut_bound
#print axioms BRW.Merged.Network.UnitFlow.cut_bound
#check @BRW.Merged.Network.cut_equality
#print axioms BRW.Merged.Network.cut_equality
#check @BRW.Merged.Network.UnitFlow.nash_williams
#print axioms BRW.Merged.Network.UnitFlow.nash_williams
#check @BRW.Merged.Network.join_mass
#print axioms BRW.Merged.Network.join_mass
#check @BRW.Merged.Network.total_cross
#print axioms BRW.Merged.Network.total_cross
#check @BRW.Merged.Network.boundary_conductance
#print axioms BRW.Merged.Network.boundary_conductance
#check @BRW.Merged.Network.forest_cut_pos
#print axioms BRW.Merged.Network.forest_cut_pos
#check @BRW.Merged.Network.deleted_eq
#print axioms BRW.Merged.Network.deleted_eq
#check @BRW.Merged.Network.deleted_conditional
#print axioms BRW.Merged.Network.deleted_conditional
#check @BRW.Merged.Triangle.all_forests
#print axioms BRW.Merged.Triangle.all_forests
#check @BRW.Merged.Triangle.total
#print axioms BRW.Merged.Triangle.total
#check @BRW.Merged.Triangle.probabilities
#print axioms BRW.Merged.Triangle.probabilities
#check @BRW.Merged.Triangle.currents
#print axioms BRW.Merged.Triangle.currents
#check @BRW.Merged.Triangle.energy
#print axioms BRW.Merged.Triangle.energy
#check @BRW.Merged.gaussian_upper
#print axioms BRW.Merged.gaussian_upper
#check @BRW.Merged.gaussian_lower
#print axioms BRW.Merged.gaussian_lower
#check @BRW.Merged.graph_le_max
#print axioms BRW.Merged.graph_le_max
#check @BRW.Merged.Heat.gaussian
#print axioms BRW.Merged.Heat.gaussian
#check @BRW.Merged.Heat.point_upper
#print axioms BRW.Merged.Heat.point_upper
#check @BRW.Merged.Heat.time
#print axioms BRW.Merged.Heat.time
#check @BRW.Merged.Heat.paths_apply
#print axioms BRW.Merged.Heat.paths_apply
#check @BRW.Merged.Heat.coordinate_position
#print axioms BRW.Merged.Heat.coordinate_position
#check @BRW.Merged.Heat.conditional_paths
#print axioms BRW.Merged.Heat.conditional_paths
#check @BRW.Merged.Heat.count_event
#print axioms BRW.Merged.Heat.count_event
#check @BRW.Merged.Heat.given_counts
#print axioms BRW.Merged.Heat.given_counts
#check @BRW.Merged.Heat.schedule_kernel
#print axioms BRW.Merged.Heat.schedule_kernel
#check @BRW.Merged.Heat.one_upper
#print axioms BRW.Merged.Heat.one_upper
#check @BRW.Merged.Heat.binomial
#print axioms BRW.Merged.Heat.binomial
#check @BRW.Merged.Heat.schedule_tail
#print axioms BRW.Merged.Heat.schedule_tail
#check @BRW.Merged.Heat.typical_upper
#print axioms BRW.Merged.Heat.typical_upper
#check @BRW.Merged.Heat.atypical_upper
#print axioms BRW.Merged.Heat.atypical_upper
#check @BRW.Merged.Heat.schedule_sup
#print axioms BRW.Merged.Heat.schedule_sup
#check @BRW.Merged.Heat.step_average
#print axioms BRW.Merged.Heat.step_average
#check @BRW.Merged.Heat.tilt_step
#print axioms BRW.Merged.Heat.tilt_step
#check @BRW.Merged.Heat.tilt_walk
#print axioms BRW.Merged.Heat.tilt_walk
#check @BRW.Merged.Heat.tilt_event
#print axioms BRW.Merged.Heat.tilt_event
#check @BRW.Merged.Heat.tilt_tail
#print axioms BRW.Merged.Heat.tilt_tail
#check @BRW.Merged.Heat.walk_tail
#print axioms BRW.Merged.Heat.walk_tail
#check @BRW.Merged.Heat.split_walk
#print axioms BRW.Merged.Heat.split_walk
#check @BRW.Merged.Heat.half_tail
#print axioms BRW.Merged.Heat.half_tail
#check @BRW.Merged.Heat.half_point
#print axioms BRW.Merged.Heat.half_point
#check @BRW.Merged.Heat.tail_le
#print axioms BRW.Merged.Heat.tail_le
#check @BRW.Merged.Heat.large_times
#print axioms BRW.Merged.Heat.large_times
#check @BRW.Merged.Heat.spatial_exp
#print axioms BRW.Merged.Heat.spatial_exp
#check @BRW.Merged.Heat.spatial_uniform
#print axioms BRW.Merged.Heat.spatial_uniform
#check @BRW.Merged.Heat.dyadic
#print axioms BRW.Merged.Heat.dyadic
#check @BRW.Merged.Heat.time_cover
#print axioms BRW.Merged.Heat.time_cover
#check @BRW.Merged.Heat.typical_half
#print axioms BRW.Merged.Heat.typical_half
#check @BRW.Merged.Heat.counts_realized
#print axioms BRW.Merged.Heat.counts_realized
#check @BRW.Merged.Heat.parity_suffix
#print axioms BRW.Merged.Heat.parity_suffix
#check @BRW.Merged.Heat.parity_injection
#print axioms BRW.Merged.Heat.parity_injection
#check @BRW.Merged.Heat.corrected_card
#print axioms BRW.Merged.Heat.corrected_card
#check @BRW.Merged.Heat.corrected_probability
#print axioms BRW.Merged.Heat.corrected_probability
#check @BRW.Merged.Heat.diffusive
#print axioms BRW.Merged.Heat.diffusive
#check @BRW.Merged.Heat.one_lower
#print axioms BRW.Merged.Heat.one_lower
#check @BRW.Merged.Heat.schedule_lower
#print axioms BRW.Merged.Heat.schedule_lower
#check @BRW.Merged.Heat.schedule_heat
#print axioms BRW.Merged.Heat.schedule_heat
#check @BRW.Merged.Heat.admissible
#print axioms BRW.Merged.Heat.admissible
#check @BRW.Merged.Heat.lower_band
#print axioms BRW.Merged.Heat.lower_band
#check @BRW.Merged.green_time_split
#print axioms BRW.Merged.green_time_split
#check @BRW.Merged.Heat.tail_eq
#print axioms BRW.Merged.Heat.tail_eq
#check @BRW.Merged.heat_tail_bound
#print axioms BRW.Merged.heat_tail_bound
#check @BRW.Ord.manyToOne
#print axioms BRW.Ord.manyToOne
#check @BRW.Ord.visits_mean
#print axioms BRW.Ord.visits_mean
#check @BRW.Ord.firstEntrance_mean
#print axioms BRW.Ord.firstEntrance_mean
#check @BRW.Ord.history_subtree_law
#print axioms BRW.Ord.history_subtree_law
#check @BRW.Ord.markedEntrantsBy_mean
#print axioms BRW.Ord.markedEntrantsBy_mean
#check @BRW.Merged.Walk.hit_sup
#print axioms BRW.Merged.Walk.hit_sup
#check @BRW.Merged.Walk.stopped_mean
#print axioms BRW.Merged.Walk.stopped_mean
#check @BRW.Merged.Walk.marked_mean
#print axioms BRW.Merged.Walk.marked_mean
#check @BRW.Merged.Walk.descendant_bound
#print axioms BRW.Merged.Walk.descendant_bound
#check @BRW.generationMean
#print axioms BRW.generationMean
#check @BRW.CriticalOffspring.mean_extraChildren
#print axioms BRW.CriticalOffspring.mean_extraChildren
#check @BRW.occupation_kernel_identity
#print axioms BRW.occupation_kernel_identity
#check @BRW.srwGPG_eq_time_sum
#print axioms BRW.srwGPG_eq_time_sum
#check @BRW.Simplified.truncateSpine
#print axioms BRW.Simplified.truncateSpine
#check @BRW.Merged.endpoint_count
#print axioms BRW.Merged.endpoint_count
#check @BRW.Merged.endpoint_finite
#print axioms BRW.Merged.endpoint_finite
#check @BRW.Simplified.endpointMeasure_univ
#print axioms BRW.Simplified.endpointMeasure_univ
#check @BRW.Simplified.finiteSpineLaw_isProbability
#print axioms BRW.Simplified.finiteSpineLaw_isProbability
#check @BRW.Simplified.annulusGreen_quadratic_of_five_le
#print axioms BRW.Simplified.annulusGreen_quadratic_of_five_le
#check @BRW.Simplified.annulusGreen_ratio_bounded_of_five_le
#print axioms BRW.Simplified.annulusGreen_ratio_bounded_of_five_le
#check @BRW.Simplified.annulusGreen_ratio_tendsto_of_five_le
#print axioms BRW.Simplified.annulusGreen_ratio_tendsto_of_five_le
#check @BRW.Merged.Boundary.layer_card
#print axioms BRW.Merged.Boundary.layer_card
#check @BRW.Merged.Boundary.layers
#print axioms BRW.Merged.Boundary.layers
#check @BRW.Merged.Boundary.far
#print axioms BRW.Merged.Boundary.far
#check @BRW.Merged.Boundary.translation
#print axioms BRW.Merged.Boundary.translation
#check @BRW.Merged.Boundary.as_sum
#print axioms BRW.Merged.Boundary.as_sum
#check @BRW.Merged.Boundary.linear_error
#print axioms BRW.Merged.Boundary.linear_error
#check @BRW.Merged.Boundary.annulus_card
#print axioms BRW.Merged.Boundary.annulus_card
#check @BRW.Merged.Boundary.quadratic
#print axioms BRW.Merged.Boundary.quadratic
#check @BRW.Merged.Boundary.ratio
#print axioms BRW.Merged.Boundary.ratio
#check @BRW.Merged.reaches_prefix_ae
#print axioms BRW.Merged.reaches_prefix_ae
#check @BRW.Simplified.prefix_totalVariation_of_five_le
#print axioms BRW.Simplified.prefix_totalVariation_of_five_le
#check @BRW.Simplified.Local.withNeighbours
#print axioms BRW.Simplified.Local.withNeighbours
#check @BRW.Simplified.finiteSpineTail_mean
#print axioms BRW.Simplified.finiteSpineTail_mean
#check @BRW.Simplified.omittedVisits_mean_tendsto_zero
#print axioms BRW.Simplified.omittedVisits_mean_tendsto_zero
#check @BRW.Simplified.spatialWindow_totalVariation
#print axioms BRW.Simplified.spatialWindow_totalVariation
#check @BRW.Merged.window_marks
#print axioms BRW.Merged.window_marks
#check @BRW.Merged.count_UI
#print axioms BRW.Merged.count_UI
#check @BRW.Merged.local_sum_limit
#print axioms BRW.Merged.local_sum_limit
#check @BRW.Simplified.reversePrefix_degree
#print axioms BRW.Simplified.reversePrefix_degree
#check @BRW.Simplified.reversePrefix_sites
#print axioms BRW.Simplified.reversePrefix_sites
#check @BRW.Simplified.jointCut_particles
#print axioms BRW.Simplified.jointCut_particles
#check @BRW.Simplified.jointCut_degrees
#print axioms BRW.Simplified.jointCut_degrees
#check @BRW.nameLaw
#print axioms BRW.nameLaw
#check @BRW.names_independent
#print axioms BRW.names_independent
#check @BRW.name_uniform
#print axioms BRW.name_uniform
#check @BRW.names_injective_ae
#print axioms BRW.names_injective_ae
#check @BRW.Simplified.vacantNetwork
#print axioms BRW.Simplified.vacantNetwork
#check @BRW.Simplified.VacantNetwork.mem_required
#print axioms BRW.Simplified.VacantNetwork.mem_required
#check @BRW.Simplified.vacantSpineStar
#print axioms BRW.Simplified.vacantSpineStar
#check @BRW.Simplified.original_true_pair
#print axioms BRW.Simplified.original_true_pair
#check @BRW.Simplified.endpoint_randomization_preserving
#print axioms BRW.Simplified.endpoint_randomization_preserving
#check @BRW.Simplified.endpoint_observe
#print axioms BRW.Simplified.endpoint_observe
#check @BRW.Simplified.vacantRayTest_transport
#print axioms BRW.Simplified.vacantRayTest_transport
#check @BRW.Merged.Star.pair_count
#print axioms BRW.Merged.Star.pair_count
#check @BRW.Merged.Star.partner_bound
#print axioms BRW.Merged.Star.partner_bound
#check @BRW.Merged.Star.alternating_eq
#print axioms BRW.Merged.Star.alternating_eq
#check @BRW.Shearer.F_succ_left
#print axioms BRW.Shearer.F_succ_left
#check @BRW.Shearer.F_succ_right
#print axioms BRW.Shearer.F_succ_right
#check @BRW.Merged.Star.positive_deletion
#print axioms BRW.Merged.Star.positive_deletion
#check @BRW.Shearer.sum_containing
#print axioms BRW.Shearer.sum_containing
#check @BRW.Shearer.bondLaw
#print axioms BRW.Shearer.bondLaw
#check @BRW.Shearer.conditionedLaw_probability
#print axioms BRW.Shearer.conditionedLaw_probability
#check @BRW.Shearer.independentCompletions_indep
#print axioms BRW.Shearer.independentCompletions_indep
#check @BRW.Shearer.independentCompletions_good
#print axioms BRW.Shearer.independentCompletions_good
#check @BRW.treeRandomization_good
#print axioms BRW.treeRandomization_good
#check @BRW.Merged.Words.true_spanning
#print axioms BRW.Merged.Words.true_spanning
#check @BRW.Merged.Words.child_iff_true
#print axioms BRW.Merged.Words.child_iff_true
#check @BRW.Merged.Words.true_adj
#print axioms BRW.Merged.Words.true_adj
#check @BRW.Merged.Words.kesten_true_tree
#print axioms BRW.Merged.Words.kesten_true_tree
#check @BRW.Merged.Star.Realized.geometry
#print axioms BRW.Merged.Star.Realized.geometry
#check @BRW.Merged.Star.net
#print axioms BRW.Merged.Star.net
#check @BRW.Merged.Words.root_component
#print axioms BRW.Merged.Words.root_component
#check @BRW.Merged.Words.retained_closed
#print axioms BRW.Merged.Words.retained_closed
#check @BRW.Merged.Words.finite_component
#print axioms BRW.Merged.Words.finite_component
#check @BRW.Merged.Words.infinite_component
#print axioms BRW.Merged.Words.infinite_component
#check @BRW.Merged.Star.outward_direction
#print axioms BRW.Merged.Star.outward_direction
#check @BRW.Merged.Star.measurable_outward
#print axioms BRW.Merged.Star.measurable_outward
#check @BRW.Simplified.public_crossing_leaves
#print axioms BRW.Simplified.public_crossing_leaves
#check @BRW.Simplified.crossing_prefixes
#print axioms BRW.Simplified.crossing_prefixes
#check @BRW.Shearer.conditionedLaw_adjoin
#print axioms BRW.Shearer.conditionedLaw_adjoin
#check @BRW.Simplified.joinedPairLaw_density
#print axioms BRW.Simplified.joinedPairLaw_density
#check @BRW.Simplified.sharedPairScore_boundary
#print axioms BRW.Simplified.sharedPairScore_boundary
#check @BRW.Merged.Star.boundary_average
#print axioms BRW.Merged.Star.boundary_average
#check @BRW.Merged.Ports.address_injective
#print axioms BRW.Merged.Ports.address_injective
#check @BRW.Merged.Ports.true_pair
#print axioms BRW.Merged.Ports.true_pair
#check @BRW.Merged.Ports.short_preserving
#print axioms BRW.Merged.Ports.short_preserving
#check @BRW.Merged.Ports.long_preserving
#print axioms BRW.Merged.Ports.long_preserving
#check @BRW.Merged.Ports.same_side
#print axioms BRW.Merged.Ports.same_side
#check @BRW.Merged.Ports.same_edge
#print axioms BRW.Merged.Ports.same_edge
#check @BRW.Merged.Ports.beyond_same
#print axioms BRW.Merged.Ports.beyond_same
#check @BRW.Merged.Ports.Complete.agree
#print axioms BRW.Merged.Ports.Complete.agree
#check @BRW.Merged.Ports.Agree.compare
#print axioms BRW.Merged.Ports.Agree.compare
#check @BRW.Merged.Ports.eventual_complete
#print axioms BRW.Merged.Ports.eventual_complete
#check @BRW.Merged.Ports.measurable_out
#print axioms BRW.Merged.Ports.measurable_out
#check @BRW.Merged.Ports.window_cap
#print axioms BRW.Merged.Ports.window_cap
#check @BRW.Merged.Ports.WindowTest.average
#print axioms BRW.Merged.Ports.WindowTest.average
#check @BRW.Merged.Ports.WindowTest.pathwise
#print axioms BRW.Merged.Ports.WindowTest.pathwise
#check @BRW.Merged.Ports.native_cross
#print axioms BRW.Merged.Ports.native_cross
#check @BRW.Merged.Ports.native_kappa
#print axioms BRW.Merged.Ports.native_kappa
#check @BRW.Merged.Ports.WindowTest.total
#print axioms BRW.Merged.Ports.WindowTest.total
#check @BRW.Merged.Ports.WindowTest.square
#print axioms BRW.Merged.Ports.WindowTest.square
#check @BRW.Merged.Annular.visits_square_finite
#print axioms BRW.Merged.Annular.visits_square_finite
#check @BRW.Merged.Annular.bounded_square
#print axioms BRW.Merged.Annular.bounded_square
#check @BRW.Merged.Annular.Early.slice
#print axioms BRW.Merged.Annular.Early.slice
#check @BRW.Merged.Annular.Early.limit
#print axioms BRW.Merged.Annular.Early.limit
#check @BRW.Merged.Annular.Stable.error_bound
#print axioms BRW.Merged.Annular.Stable.error_bound
#check @BRW.Merged.Annular.Stable.limit
#print axioms BRW.Merged.Annular.Stable.limit
#check @BRW.Merged.Annular.earlySum_early
#print axioms BRW.Merged.Annular.earlySum_early
#check @BRW.Merged.Annular.earlySum_eq
#print axioms BRW.Merged.Annular.earlySum_eq
#check @BRW.Merged.Ports.WindowTest.stabilize
#print axioms BRW.Merged.Ports.WindowTest.stabilize
#check @BRW.Merged.Ports.endpointMean_eq
#print axioms BRW.Merged.Ports.endpointMean_eq
#check @BRW.Merged.Ports.WindowTest.limit
#print axioms BRW.Merged.Ports.WindowTest.limit
#check @BRW.Merged.Star.in_window_iff
#print axioms BRW.Merged.Star.in_window_iff
#check @BRW.Merged.Star.Spine.level_lt
#print axioms BRW.Merged.Star.Spine.level_lt
#check @BRW.Merged.Ports.WindowTest.exchange
#print axioms BRW.Merged.Ports.WindowTest.exchange
#check @BRW.Merged.Ports.exchange_cylinder
#print axioms BRW.Merged.Ports.exchange_cylinder
#check @BRW.Merged.Ports.generators_pi
#print axioms BRW.Merged.Ports.generators_pi
#check @BRW.Merged.Ports.fibre
#print axioms BRW.Merged.Ports.fibre
#check @BRW.Merged.Ports.recover
#print axioms BRW.Merged.Ports.recover
#check @BRW.Merged.Ports.version
#print axioms BRW.Merged.Ports.version
#check @BRW.Merged.Ports.determined
#print axioms BRW.Merged.Ports.determined
#check @BRW.Merged.Star.subsets_countable
#print axioms BRW.Merged.Star.subsets_countable
#check @BRW.Merged.Star.Geometry.crossing_finite
#print axioms BRW.Merged.Star.Geometry.crossing_finite
#check @BRW.Merged.Star.Regular.atoms
#print axioms BRW.Merged.Star.Regular.atoms
#check @BRW.Merged.Star.Regular.atomic_mean
#print axioms BRW.Merged.Star.Regular.atomic_mean
#check @BRW.Merged.Star.Regular.boundary_mean
#print axioms BRW.Merged.Star.Regular.boundary_mean
#check @BRW.Merged.Star.selections
#print axioms BRW.Merged.Star.selections
#check @BRW.Merged.Star.occurrence_le_one
#print axioms BRW.Merged.Star.occurrence_le_one
#check @BRW.Merged.Star.sides_strict
#print axioms BRW.Merged.Star.sides_strict
#check @BRW.Merged.Star.posterior_data
#print axioms BRW.Merged.Star.posterior_data
#check @BRW.Merged.Ports.reads_joint
#print axioms BRW.Merged.Ports.reads_joint
#check @BRW.Merged.Ports.joint_bounded
#print axioms BRW.Merged.Ports.joint_bounded
#check @BRW.Merged.Ports.joint_capped
#print axioms BRW.Merged.Ports.joint_capped
#check @BRW.Merged.Star.Realized.bounded_finite
#print axioms BRW.Merged.Star.Realized.bounded_finite
#check @BRW.Merged.Star.regular
#print axioms BRW.Merged.Star.regular
#check @BRW.Merged.Star.box
#print axioms BRW.Merged.Star.box
#check @BRW.Merged.Star.window
#print axioms BRW.Merged.Star.window
#check @BRW.Merged.Star.beyond_mono
#print axioms BRW.Merged.Star.beyond_mono
#check @BRW.Merged.Star.Spine.step_sum
#print axioms BRW.Merged.Star.Spine.step_sum
#check @BRW.Merged.Network.combination_zero
#print axioms BRW.Merged.Network.combination_zero
#check @BRW.Merged.Network.energy_combination
#print axioms BRW.Merged.Network.energy_combination
#check @BRW.Merged.Network.combination_inner
#print axioms BRW.Merged.Network.combination_inner
#check @BRW.Merged.Network.segment_sq
#print axioms BRW.Merged.Network.segment_sq
#check @BRW.Merged.Star.Regular.expected
#print axioms BRW.Merged.Star.Regular.expected
#check @BRW.Merged.Tree.branchProb
#print axioms BRW.Merged.Tree.branchProb
#check @BRW.Merged.Tree.branchProb_pos
#print axioms BRW.Merged.Tree.branchProb_pos
#check @BRW.Merged.Walk.capped_mean
#print axioms BRW.Merged.Walk.capped_mean
#check @BRW.Ord.hitBy_sphere_le
#print axioms BRW.Ord.hitBy_sphere_le
#check @BRW.Ord.radius_double_le
#print axioms BRW.Ord.radius_double_le
#check @BRW.Merged.Walk.doubling
#print axioms BRW.Merged.Walk.doubling
#check @BRW.Merged.Walk.harmonic
#print axioms BRW.Merged.Walk.harmonic
#check @BRW.Merged.Walk.capped_green
#print axioms BRW.Merged.Walk.capped_green
#check @BRW.Merged.Walk.green_after_time
#print axioms BRW.Merged.Walk.green_after_time
#check @BRW.Merged.Walk.green_entry
#print axioms BRW.Merged.Walk.green_entry
#check @BRW.Merged.Walk.hit_bound
#print axioms BRW.Merged.Walk.hit_bound
#check @BRW.Merged.Walk.integer_radius
#print axioms BRW.Merged.Walk.integer_radius
#check @BRW.Merged.Walk.small_cube
#print axioms BRW.Merged.Walk.small_cube
#check @BRW.Merged.Walk.cube_first
#print axioms BRW.Merged.Walk.cube_first
#check @BRW.Merged.Walk.stopped_cube
#print axioms BRW.Merged.Walk.stopped_cube
#check @BRW.Merged.Walk.integer_cube_bound
#print axioms BRW.Merged.Walk.integer_cube_bound
#check @BRW.Merged.Capacity.visitsSet
#print axioms BRW.Merged.Capacity.visitsSet
#check @BRW.Merged.Capacity.hit
#print axioms BRW.Merged.Capacity.hit
#check @BRW.Merged.Capacity.children
#print axioms BRW.Merged.Capacity.children
#check @BRW.Merged.Capacity.enters_mean
#print axioms BRW.Merged.Capacity.enters_mean
#check @BRW.Merged.Capacity.deficit
#print axioms BRW.Merged.Capacity.deficit
#check @BRW.Merged.Capacity.avg_le
#print axioms BRW.Merged.Capacity.avg_le
#check @BRW.Merged.Capacity.quadratic
#print axioms BRW.Merged.Capacity.quadratic
#check @BRW.Merged.Capacity.charge_decay
#print axioms BRW.Merged.Capacity.charge_decay
#check @BRW.Merged.Capacity.potential_finite
#print axioms BRW.Merged.Capacity.potential_finite
#check @BRW.Merged.Capacity.resolvent
#print axioms BRW.Merged.Capacity.resolvent
#check @BRW.Merged.Capacity.representation
#print axioms BRW.Merged.Capacity.representation
#check @BRW.Merged.Capacity.branchingCapacity
#print axioms BRW.Merged.Capacity.branchingCapacity
#check @BRW.Merged.Capacity.has_sum
#print axioms BRW.Merged.Capacity.has_sum
#check @BRW.Merged.Capacity.capacity_limit
#print axioms BRW.Merged.Capacity.capacity_limit
#check @BRW.Merged.Capacity.center
#print axioms BRW.Merged.Capacity.center
#check @BRW.Merged.Capacity.capacity_nonneg
#print axioms BRW.Merged.Capacity.capacity_nonneg
#check @BRW.Merged.Capacity.capacity_mono
#print axioms BRW.Merged.Capacity.capacity_mono
#check @BRW.Merged.Capacity.capacity_pos
#print axioms BRW.Merged.Capacity.capacity_pos
#check @BRW.Merged.Capacity.distant_set
#print axioms BRW.Merged.Capacity.distant_set
#check @BRW.Merged.Capacity.far
#print axioms BRW.Merged.Capacity.far
#check @BRW.Merged.Capacity.gradient
#print axioms BRW.Merged.Capacity.gradient
#check @BRW.Merged.Capacity.difference
#print axioms BRW.Merged.Capacity.difference
#check @BRW.Merged.Capacity.ratio_error
#print axioms BRW.Merged.Capacity.ratio_error
#check @BRW.Merged.Capacity.ratio
#print axioms BRW.Merged.Capacity.ratio
#check @BRW.Merged.Capacity.fixed_bound
#print axioms BRW.Merged.Capacity.fixed_bound
#check @BRW.Merged.Capacity.three
#print axioms BRW.Merged.Capacity.three
#check @BRW.Merged.Capacity.g_square
#print axioms BRW.Merged.Capacity.g_square
#check @BRW.Merged.Capacity.g_convolution
#print axioms BRW.Merged.Capacity.g_convolution
#check @BRW.Merged.Capacity.vanishing
#print axioms BRW.Merged.Capacity.vanishing
#check @BRW.Merged.Capacity.moving_sum
#print axioms BRW.Merged.Capacity.moving_sum
#check @BRW.Merged.Capacity.summable_charge
#print axioms BRW.Merged.Capacity.summable_charge
#check @BRW.Merged.Capacity.summable_potential
#print axioms BRW.Merged.Capacity.summable_potential
#check @BRW.Merged.Capacity.potential_limit
#print axioms BRW.Merged.Capacity.potential_limit
#check @BRW.Merged.Capacity.translated_visits
#print axioms BRW.Merged.Capacity.translated_visits
#check @BRW.Merged.Capacity.translate_green
#print axioms BRW.Merged.Capacity.translate_green
#check @BRW.Merged.Capacity.translate_capacity
#print axioms BRW.Merged.Capacity.translate_capacity
#check @BRW.Merged.Capacity.uniform_finite
#print axioms BRW.Merged.Capacity.uniform_finite
#check @BRW.Merged.Capacity.Exterior.compare
#print axioms BRW.Merged.Capacity.Exterior.compare
#check @BRW.Merged.Capacity.Exterior.P_real
#print axioms BRW.Merged.Capacity.Exterior.P_real
#check @BRW.Merged.Capacity.Exterior.P_green
#print axioms BRW.Merged.Capacity.Exterior.P_green
#check @BRW.Merged.Capacity.Exterior.translate
#print axioms BRW.Merged.Capacity.Exterior.translate
#check @BRW.Merged.Capacity.Exterior.duality
#print axioms BRW.Merged.Capacity.Exterior.duality
#check @BRW.Merged.Capacity.Exterior.upper_test
#print axioms BRW.Merged.Capacity.Exterior.upper_test
#check @BRW.Merged.Capacity.Exterior.uniform_ratio
#print axioms BRW.Merged.Capacity.Exterior.uniform_ratio
#check @BRW.Merged.Capacity.Exterior.step_gradient
#print axioms BRW.Merged.Capacity.Exterior.step_gradient
#check @BRW.Merged.Capacity.Exterior.mask_zero
#print axioms BRW.Merged.Capacity.Exterior.mask_zero
#check @BRW.Merged.Capacity.Exterior.mask_one
#print axioms BRW.Merged.Capacity.Exterior.mask_one
#check @BRW.Merged.Capacity.Exterior.mask_bounds
#print axioms BRW.Merged.Capacity.Exterior.mask_bounds
#check @BRW.Merged.Capacity.Exterior.gap
#print axioms BRW.Merged.Capacity.Exterior.gap
#check @BRW.Merged.Capacity.Exterior.upper
#print axioms BRW.Merged.Capacity.Exterior.upper
#check @BRW.Merged.Capacity.Exterior.mean_le_hit
#print axioms BRW.Merged.Capacity.Exterior.mean_le_hit
#check @BRW.Merged.Capacity.Exterior.abs_defect
#print axioms BRW.Merged.Capacity.Exterior.abs_defect
#check @BRW.Merged.Capacity.Exterior.radial
#print axioms BRW.Merged.Capacity.Exterior.radial
#check @BRW.Merged.Capacity.Exterior.kernel_sum
#print axioms BRW.Merged.Capacity.Exterior.kernel_sum
#check @BRW.Merged.Capacity.Exterior.scaled_correction
#print axioms BRW.Merged.Capacity.Exterior.scaled_correction
#check @BRW.Merged.Capacity.Exterior.equation
#print axioms BRW.Merged.Capacity.Exterior.equation
#check @BRW.Merged.Capacity.Exterior.potential_eq
#print axioms BRW.Merged.Capacity.Exterior.potential_eq
#check @BRW.Merged.Capacity.Exterior.positive_case
#print axioms BRW.Merged.Capacity.Exterior.positive_case
#check @BRW.Merged.Capacity.Exterior.barrier_test
#print axioms BRW.Merged.Capacity.Exterior.barrier_test
#check @BRW.Merged.Capacity.Exterior.suppress
#print axioms BRW.Merged.Capacity.Exterior.suppress
#check @BRW.Merged.Capacity.Exterior.coefficient
#print axioms BRW.Merged.Capacity.Exterior.coefficient
#check @BRW.Merged.Capacity.Exterior.lower
#print axioms BRW.Merged.Capacity.Exterior.lower
#check @BRW.Merged.Capacity.shifted_ball
#print axioms BRW.Merged.Capacity.shifted_ball
#check @BRW.Merged.Capacity.ball_capacity
#print axioms BRW.Merged.Capacity.ball_capacity
#check @BRW.Merged.Region.count_mean
#print axioms BRW.Merged.Region.count_mean
#check @BRW.Merged.Region.set_second
#print axioms BRW.Merged.Region.set_second
#check @BRW.Merged.Region.set_cs
#print axioms BRW.Merged.Region.set_cs
#check @BRW.Merged.Region.convolution_bound
#print axioms BRW.Merged.Region.convolution_bound
#check @BRW.Merged.Region.three_green
#print axioms BRW.Merged.Region.three_green
#check @BRW.Merged.Region.quadratic_bound
#print axioms BRW.Merged.Region.quadratic_bound
#check @BRW.Merged.Region.cube_mass_lower
#print axioms BRW.Merged.Region.cube_mass_lower
#check @BRW.Merged.Region.cube_hit_lower
#print axioms BRW.Merged.Region.cube_hit_lower
#check @BRW.Merged.Region.distant_integer_upper
#print axioms BRW.Merged.Region.distant_integer_upper
#check @BRW.Merged.Region.distant_cube
#print axioms BRW.Merged.Region.distant_cube
#check @BRW.Merged.Region.two_sided_five
#print axioms BRW.Merged.Region.two_sided_five
#check @BRW.Merged.Star.Spine.edge_injective
#print axioms BRW.Merged.Star.Spine.edge_injective
#check @BRW.Merged.Star.bounded_posterior
#print axioms BRW.Merged.Star.bounded_posterior
#check @BRW.Merged.Star.Spine.exterior
#print axioms BRW.Merged.Star.Spine.exterior
#check @BRW.Merged.Star.Spine.current_bound
#print axioms BRW.Merged.Star.Spine.current_bound
#check @BRW.Merged.Star.Spine.eventually_full
#print axioms BRW.Merged.Star.Spine.eventually_full
#check @BRW.Merged.Star.Regular.full_mean
#print axioms BRW.Merged.Star.Regular.full_mean
#check @BRW.Merged.Star.mean_tendsto
#print axioms BRW.Merged.Star.mean_tendsto
#check @BRW.Merged.Star.Regular.supported
#print axioms BRW.Merged.Star.Regular.supported
#check @BRW.Merged.Star.Regular.middle_charge
#print axioms BRW.Merged.Star.Regular.middle_charge
#check @BRW.Merged.Star.Regular.exhaust
#print axioms BRW.Merged.Star.Regular.exhaust
#check @BRW.Merged.Star.Regular.upper
#print axioms BRW.Merged.Star.Regular.upper
#check @BRW.Merged.Star.to_spine
#print axioms BRW.Merged.Star.to_spine
#check @BRW.Merged.Star.pooled_beyond
#print axioms BRW.Merged.Star.pooled_beyond
#check @BRW.Merged.Star.tip_bound
#print axioms BRW.Merged.Star.tip_bound
#check @BRW.Merged.Star.join_hit
#print axioms BRW.Merged.Star.join_hit
#check @BRW.Merged.Star.pooled_finite_pos
#print axioms BRW.Merged.Star.pooled_finite_pos
#check @BRW.Merged.Star.weighted_join
#print axioms BRW.Merged.Star.weighted_join
#check @BRW.Merged.Star.charge_forest_le
#print axioms BRW.Merged.Star.charge_forest_le
#check @BRW.Merged.Star.strict_moment_identity
#print axioms BRW.Merged.Star.strict_moment_identity
#check @BRW.Merged.Star.strict_moment_bound
#print axioms BRW.Merged.Star.strict_moment_bound
#check @BRW.Merged.Star.charge_given_tree
#print axioms BRW.Merged.Star.charge_given_tree
#check @BRW.Merged.Star.endpoint_cost
#print axioms BRW.Merged.Star.endpoint_cost
#check @BRW.Merged.Star.annular_cost
#print axioms BRW.Merged.Star.annular_cost
#check @BRW.Merged.Star.charge_test
#print axioms BRW.Merged.Star.charge_test
#check @BRW.Merged.Star.finite_radius_cost
#print axioms BRW.Merged.Star.finite_radius_cost
#check @BRW.Merged.Mixture.mass
#print axioms BRW.Merged.Mixture.mass
#check @BRW.Merged.Mixture.mean
#print axioms BRW.Merged.Mixture.mean
#check @BRW.Merged.Mixture.variance
#print axioms BRW.Merged.Mixture.variance
#check @BRW.Merged.Mixture.biased_sum
#print axioms BRW.Merged.Mixture.biased_sum
#check @BRW.Merged.Mixture.infinite_second
#print axioms BRW.Merged.Mixture.infinite_second
#check @BRW.Merged.Mixture.example_law
#print axioms BRW.Merged.Mixture.example_law
#check @BRW.Simplified.missingEndpoints_observed
#print axioms BRW.Simplified.missingEndpoints_observed
#check @BRW.Simplified.height_le_add_dist
#print axioms BRW.Simplified.height_le_add_dist
#check @BRW.Merged.height_lipschitz
#print axioms BRW.Merged.height_lipschitz
#check @BRW.Simplified.present_inside_height
#print axioms BRW.Simplified.present_inside_height
#check @BRW.Merged.axis_start
#print axioms BRW.Merged.axis_start
#check @BRW.Merged.axis_finish
#print axioms BRW.Merged.axis_finish
#check @BRW.Merged.axis_step
#print axioms BRW.Merged.axis_step
#check @BRW.Merged.uses_axis
#print axioms BRW.Merged.uses_axis
#check @BRW.Merged.axis_card
#print axioms BRW.Merged.axis_card
#check @BRW.Merged.route_length
#print axioms BRW.Merged.route_length
#check @BRW.Simplified.shiftedSite_zero
#print axioms BRW.Simplified.shiftedSite_zero
#check @BRW.Simplified.radius_shiftedSite_ge
#print axioms BRW.Simplified.radius_shiftedSite_ge
#check @BRW.Simplified.routedCrossing_present
#print axioms BRW.Simplified.routedCrossing_present
#check @BRW.Simplified.displacedStep_divergence
#print axioms BRW.Simplified.displacedStep_divergence
#check @BRW.Simplified.displacedSpineFlow_unit
#print axioms BRW.Simplified.displacedSpineFlow_unit
#check @BRW.Simplified.displacedSpineFlow_zero_of_missing
#print axioms BRW.Simplified.displacedSpineFlow_zero_of_missing
#check @BRW.Merged.Route.cross
#print axioms BRW.Merged.Route.cross
#check @BRW.Merged.Route.Block
#print axioms BRW.Merged.Route.Block
#check @BRW.Merged.Route.Block.append
#print axioms BRW.Merged.Route.Block.append
#check @BRW.Merged.Route.Block.reverse
#print axioms BRW.Merged.Route.Block.reverse
#check @BRW.Merged.Route.increasing
#print axioms BRW.Merged.Route.increasing
#check @BRW.Merged.Route.one_axis
#print axioms BRW.Merged.Route.one_axis
#check @BRW.Merged.Route.partial_walk
#print axioms BRW.Merged.Route.partial_walk
#check @BRW.Merged.Route.walk
#print axioms BRW.Merged.Route.walk
#check @BRW.Merged.Route.replacement
#print axioms BRW.Merged.Route.replacement
#check @BRW.Merged.Route.replacement_bound
#print axioms BRW.Merged.Route.replacement_bound
#check @BRW.Merged.Route.every_step
#print axioms BRW.Merged.Route.every_step
#check @BRW.Merged.Route.Blocks.time_tendsto
#print axioms BRW.Merged.Route.Blocks.time_tendsto
#check @BRW.Merged.Route.Blocks.consistent
#print axioms BRW.Merged.Route.Blocks.consistent
#check @BRW.Merged.Route.Blocks.path_eq
#print axioms BRW.Merged.Route.Blocks.path_eq
#check @BRW.Merged.Route.Blocks.arrival
#print axioms BRW.Merged.Route.Blocks.arrival
#check @BRW.Merged.Route.Blocks.takes_step
#print axioms BRW.Merged.Route.Blocks.takes_step
#check @BRW.Merged.Route.Blocks.goes_to_infinity
#print axioms BRW.Merged.Route.Blocks.goes_to_infinity
#check @BRW.Merged.Route.Blocks.segment_cross
#print axioms BRW.Merged.Route.Blocks.segment_cross
#check @BRW.Merged.Route.Blocks.total_cross
#print axioms BRW.Merged.Route.Blocks.total_cross
#check @BRW.Merged.Route.Realizes
#print axioms BRW.Merged.Route.Realizes
#check @BRW.Merged.Route.infinite_path
#print axioms BRW.Merged.Route.infinite_path
#check @BRW.Simplified.shiftedSite_of_height_le_four
#print axioms BRW.Simplified.shiftedSite_of_height_le_four
#check @BRW.Simplified.routedCrossing_single_step
#print axioms BRW.Simplified.routedCrossing_single_step
#check @BRW.Simplified.routedCrossing_between
#print axioms BRW.Simplified.routedCrossing_between
#check @BRW.Merged.Route.next_between
#print axioms BRW.Merged.Route.next_between
#check @BRW.Merged.Route.two_ends
#print axioms BRW.Merged.Route.two_ends
#check @BRW.Merged.Route.nonzero_height
#print axioms BRW.Merged.Route.nonzero_height
#check @BRW.Merged.Route.all_inside
#print axioms BRW.Merged.Route.all_inside
#check @BRW.Merged.Route.positive_eq
#print axioms BRW.Merged.Route.positive_eq
#check @BRW.Merged.Route.once
#print axioms BRW.Merged.Route.once
#check @BRW.Merged.Route.actual_once
#print axioms BRW.Merged.Route.actual_once
#check @BRW.Merged.height_comparable
#print axioms BRW.Merged.height_comparable
#check @BRW.Merged.Route.radial_cap
#print axioms BRW.Merged.Route.radial_cap
#check @BRW.Merged.Route.scale_box
#print axioms BRW.Merged.Route.scale_box
#check @BRW.Simplified.routedCrossing_near
#print axioms BRW.Simplified.routedCrossing_near
#check @BRW.Simplified.routed_scales
#print axioms BRW.Simplified.routed_scales
#check @BRW.Simplified.shiftedSite_atom_le
#print axioms BRW.Simplified.shiftedSite_atom_le
#check @BRW.Simplified.routeUse_le_scale
#print axioms BRW.Simplified.routeUse_le_scale
#check @BRW.Simplified.routeUse_column
#print axioms BRW.Simplified.routeUse_column
#check @BRW.Simplified.displacedStep_origin_bound
#print axioms BRW.Simplified.displacedStep_origin_bound
#check @BRW.Simplified.spineBoxVisits_mean
#print axioms BRW.Simplified.spineBoxVisits_mean
#check @BRW.Simplified.integrable_sampledCrossings
#print axioms BRW.Simplified.integrable_sampledCrossings
#check @BRW.Simplified.conditionalSpineFlow_unit
#print axioms BRW.Simplified.conditionalSpineFlow_unit
#check @BRW.Simplified.condExp_sharedCoordinate
#print axioms BRW.Simplified.condExp_sharedCoordinate
#check @BRW.Simplified.shiftAverage_eq_sum
#print axioms BRW.Simplified.shiftAverage_eq_sum
#check @BRW.Simplified.displacedCurrent_eq_fibres
#print axioms BRW.Simplified.displacedCurrent_eq_fibres
#check @BRW.Simplified.forestLaw
#print axioms BRW.Simplified.forestLaw
#check @BRW.Simplified.forest_avoid_le
#print axioms BRW.Simplified.forest_avoid_le
#check @BRW.Simplified.forest_round
#print axioms BRW.Simplified.forest_round
#check @BRW.Simplified.Exploration.batchSize_mass
#print axioms BRW.Simplified.Exploration.batchSize_mass
#check @BRW.Simplified.Exploration.frontier_preserving
#print axioms BRW.Simplified.Exploration.frontier_preserving
#check @BRW.Simplified.Exploration.frontier_restart
#print axioms BRW.Simplified.Exploration.frontier_restart
#check @BRW.Simplified.Exploration.runRound_norm_le
#print axioms BRW.Simplified.Exploration.runRound_norm_le
#check @BRW.Simplified.forest_round_restart_le_half
#print axioms BRW.Simplified.forest_round_restart_le_half
#check @BRW.Simplified.Exploration.stopped_round
#print axioms BRW.Simplified.Exploration.stopped_round
#check @BRW.Simplified.forest_rounds_tail
#print axioms BRW.Simplified.forest_rounds_tail
#check @BRW.Simplified.selectedBushes_preserving
#print axioms BRW.Simplified.selectedBushes_preserving
#check @BRW.Simplified.sidePrefix_probability
#print axioms BRW.Simplified.sidePrefix_probability
#check @BRW.Simplified.allSideBushes_probability
#print axioms BRW.Simplified.allSideBushes_probability
#check @BRW.Simplified.spine_missing_tail
#print axioms BRW.Simplified.spine_missing_tail
#check @BRW.Simplified.box_square_le_of_parts
#print axioms BRW.Simplified.box_square_le_of_parts
#check @BRW.Simplified.shellShiftScale_bounds
#print axioms BRW.Simplified.shellShiftScale_bounds
#check @BRW.Simplified.cube_spine_green_bound
#print axioms BRW.Simplified.cube_spine_green_bound
#check @BRW.Simplified.shiftAverage_visit_le
#print axioms BRW.Simplified.shiftAverage_visit_le
#check @BRW.Simplified.conditional_square_on
#print axioms BRW.Simplified.conditional_square_on
#check @BRW.Simplified.sum_shell_cube_visits
#print axioms BRW.Simplified.sum_shell_cube_visits
#check @BRW.Simplified.shell_visits_square_bound
#print axioms BRW.Simplified.shell_visits_square_bound
#check @BRW.Simplified.largeShellEnergy_scale
#print axioms BRW.Simplified.largeShellEnergy_scale
#check @BRW.Merged.Route.discrete
#print axioms BRW.Merged.Route.discrete
#check @BRW.Merged.Route.nearest
#print axioms BRW.Merged.Route.nearest
#check @BRW.Simplified.smallSite_missing
#print axioms BRW.Simplified.smallSite_missing
#check @BRW.Merged.choice_bound
#print axioms BRW.Merged.choice_bound
#check @BRW.Merged.every_scale
#print axioms BRW.Merged.every_scale
#check @BRW.Simplified.shellHole_union
#print axioms BRW.Simplified.shellHole_union
#check @BRW.Simplified.shellHole_probability
#print axioms BRW.Simplified.shellHole_probability
#check @BRW.Simplified.smallSite_occupation
#print axioms BRW.Simplified.smallSite_occupation
#check @BRW.Merged.Route.beyond_third
#print axioms BRW.Merged.Route.beyond_third
#check @BRW.Simplified.mean_input_outside
#print axioms BRW.Simplified.mean_input_outside
#check @BRW.Simplified.routeUse_finite_row
#print axioms BRW.Simplified.routeUse_finite_row
#check @BRW.Simplified.smallShell_good_energy
#print axioms BRW.Simplified.smallShell_good_energy
#check @BRW.Simplified.shell_crossing_fourth
#print axioms BRW.Simplified.shell_crossing_fourth
#check @BRW.Simplified.shell_energy_on_event
#print axioms BRW.Simplified.shell_energy_on_event
#check @BRW.Simplified.conditionalSpineFlow_core_energy
#print axioms BRW.Simplified.conditionalSpineFlow_core_energy
#check @BRW.Merged.ceiling_comparable
#print axioms BRW.Merged.ceiling_comparable
#check @BRW.Merged.sublinear_radius
#print axioms BRW.Merged.sublinear_radius
#check @BRW.Merged.balance_powers
#print axioms BRW.Merged.balance_powers
#check @BRW.Merged.balanced_exponent
#print axioms BRW.Merged.balanced_exponent
#check @BRW.Merged.balanced_bound
#print axioms BRW.Merged.balanced_bound
#check @BRW.Simplified.mean_energy_of_shell
#print axioms BRW.Simplified.mean_energy_of_shell
#check @BRW.Merged.finite_mean_energy
#print axioms BRW.Merged.finite_mean_energy
#check @BRW.Merged.resistance_comparison
#print axioms BRW.Merged.resistance_comparison
#check @BRW.Merged.transience
#print axioms BRW.Merged.transience
#check @BRW.Merged.OnTrace.bonds
#print axioms BRW.Merged.OnTrace.bonds
#check @BRW.Merged.OnTrace.factorization
#print axioms BRW.Merged.OnTrace.factorization
#check @BRW.Merged.OnTrace.supported_ae
#print axioms BRW.Merged.OnTrace.supported_ae
#check @BRW.Merged.OnTrace.divergence_ae
#print axioms BRW.Merged.OnTrace.divergence_ae
#check @BRW.Merged.OnTrace.contraction
#print axioms BRW.Merged.OnTrace.contraction
#check @BRW.Merged.OnTrace.valid_ae
#print axioms BRW.Merged.OnTrace.valid_ae
#check @BRW.Simplified.Dimer.base_eq_iff
#print axioms BRW.Simplified.Dimer.base_eq_iff
#check @BRW.Simplified.Dimer.mem_sites_base
#print axioms BRW.Simplified.Dimer.mem_sites_base
#check @BRW.Simplified.Dimer.Colony
#print axioms BRW.Simplified.Dimer.Colony
#check @BRW.Simplified.Dimer.finite_dimer_fibres
#print axioms BRW.Simplified.Dimer.finite_dimer_fibres
#check @BRW.Simplified.Dimer.locallyFinite_ae
#print axioms BRW.Simplified.Dimer.locallyFinite_ae
#check @BRW.Merged.Contracted.Link.bridge
#print axioms BRW.Merged.Contracted.Link.bridge
#check @BRW.Merged.Contracted.is_tree
#print axioms BRW.Merged.Contracted.is_tree
#check @BRW.Merged.Contracted.unique_ray
#print axioms BRW.Merged.Contracted.unique_ray
#check @BRW.Simplified.Dimer.bonds_card_le_two
#print axioms BRW.Simplified.Dimer.bonds_card_le_two
#check @BRW.Simplified.Dimer.joiningBonds
#print axioms BRW.Simplified.Dimer.joiningBonds
#check @BRW.Merged.GammaEdge
#print axioms BRW.Merged.GammaEdge
#check @BRW.Merged.finite_gamma_inc
#print axioms BRW.Merged.finite_gamma_inc
#check @BRW.Merged.Contracted.Link.gamma
#print axioms BRW.Merged.Contracted.Link.gamma
#check @BRW.Merged.Contracted.Link.gamma_ends
#print axioms BRW.Merged.Contracted.Link.gamma_ends
#check @BRW.Merged.Contracted.Link.gamma_bond
#print axioms BRW.Merged.Contracted.Link.gamma_bond
#check @BRW.Merged.Contracted.Link.gamma_injective
#print axioms BRW.Merged.Contracted.Link.gamma_injective
#check @BRW.Merged.gamma_contains
#print axioms BRW.Merged.gamma_contains
#check @BRW.Merged.gamma_connected
#print axioms BRW.Merged.gamma_connected
#check @BRW.Merged.gamma_network
#print axioms BRW.Merged.gamma_network
#check @BRW.Merged.representative
#print axioms BRW.Merged.representative
#check @BRW.Merged.project_root
#print axioms BRW.Merged.project_root
#check @BRW.Merged.project_base
#print axioms BRW.Merged.project_base
#check @BRW.Merged.project_finite
#print axioms BRW.Merged.project_finite
#check @BRW.Merged.copyBond
#print axioms BRW.Merged.copyBond
#check @BRW.Simplified.Dimer.formalRootPort
#print axioms BRW.Simplified.Dimer.formalRootPort
#check @BRW.Simplified.Dimer.exits
#print axioms BRW.Simplified.Dimer.exits
#check @BRW.Simplified.Dimer.Fits
#print axioms BRW.Simplified.Dimer.Fits
#check @BRW.Simplified.Dimer.labelCount_le_factorial
#print axioms BRW.Simplified.Dimer.labelCount_le_factorial
#check @BRW.Simplified.Dimer.singleton_weight_lower
#print axioms BRW.Simplified.Dimer.singleton_weight_lower
#check @BRW.Simplified.Dimer.entranceIndependent
#print axioms BRW.Simplified.Dimer.entranceIndependent
#check @BRW.Merged.Ports.no_geometric_weight
#print axioms BRW.Merged.Ports.no_geometric_weight
#check @BRW.Simplified.Dimer.insertion_card
#print axioms BRW.Simplified.Dimer.insertion_card
#check @BRW.Simplified.Dimer.insertion_sites
#print axioms BRW.Simplified.Dimer.insertion_sites
#check @BRW.Simplified.Dimer.insertion_exits
#print axioms BRW.Simplified.Dimer.insertion_exits
#check @BRW.Simplified.Dimer.insertionFactor
#print axioms BRW.Simplified.Dimer.insertionFactor
#check @BRW.Simplified.Dimer.insertion_mass
#print axioms BRW.Simplified.Dimer.insertion_mass
#check @BRW.Simplified.Dimer.insertion_subtree_law
#print axioms BRW.Simplified.Dimer.insertion_subtree_law
#check @BRW.Merged.Ports.fixed
#print axioms BRW.Merged.Ports.fixed
#check @BRW.Merged.Ports.constant
#print axioms BRW.Merged.Ports.constant
#check @BRW.Merged.Ports.deletion
#print axioms BRW.Merged.Ports.deletion
#check @BRW.Merged.Ports.weight_pos
#print axioms BRW.Merged.Ports.weight_pos
#check @BRW.Merged.Ports.constant_pos
#print axioms BRW.Merged.Ports.constant_pos
#check @BRW.Merged.Ports.half
#print axioms BRW.Merged.Ports.half
#check @BRW.Simplified.Dimer.portCoefficient_spec
#print axioms BRW.Simplified.Dimer.portCoefficient_spec
#check @BRW.Simplified.Dimer.colony_names_law
#print axioms BRW.Simplified.Dimer.colony_names_law
#check @BRW.Simplified.Dimer.tableMarkMeasure_atom
#print axioms BRW.Simplified.Dimer.tableMarkMeasure_atom
#check @BRW.Simplified.Dimer.actual_mark_cylinder
#print axioms BRW.Simplified.Dimer.actual_mark_cylinder
#check @BRW.Simplified.Dimer.weight_relabel
#print axioms BRW.Simplified.Dimer.weight_relabel
#check @BRW.Simplified.Dimer.portCoefficient_relabel
#print axioms BRW.Simplified.Dimer.portCoefficient_relabel
#check @BRW.Simplified.Dimer.mark_product_relabel
#print axioms BRW.Simplified.Dimer.mark_product_relabel
#check @BRW.Simplified.Dimer.publicProbes_separate
#print axioms BRW.Simplified.Dimer.publicProbes_separate
#check @BRW.Merged.obs_measurable
#print axioms BRW.Merged.obs_measurable
#check @BRW.Merged.posterior_same
#print axioms BRW.Merged.posterior_same
#check @BRW.Merged.Contracted.Link.component
#print axioms BRW.Merged.Contracted.Link.component
#check @BRW.Merged.Contracted.named_component
#print axioms BRW.Merged.Contracted.named_component
#check @BRW.Merged.free_uncrossed
#print axioms BRW.Merged.free_uncrossed
#check @BRW.Merged.Ports.eligible
#print axioms BRW.Merged.Ports.eligible
#check @BRW.Merged.Ports.assigned
#print axioms BRW.Merged.Ports.assigned
#check @BRW.Merged.Ports.colony_fibre
#print axioms BRW.Merged.Ports.colony_fibre
#check @BRW.Simplified.Dimer.BranchShape.ordered_assignment_unique
#print axioms BRW.Simplified.Dimer.BranchShape.ordered_assignment_unique
#check @BRW.Simplified.Dimer.named_simplex_mass
#print axioms BRW.Simplified.Dimer.named_simplex_mass
#check @BRW.Simplified.Dimer.RankedChart.address_probability
#print axioms BRW.Simplified.Dimer.RankedChart.address_probability
#check @BRW.Simplified.Dimer.BranchShape.node_products
#print axioms BRW.Simplified.Dimer.BranchShape.node_products
#check @BRW.Simplified.Dimer.BranchShape.endpoint_assignment_density
#print axioms BRW.Simplified.Dimer.BranchShape.endpoint_assignment_density
#check @BRW.Simplified.Dimer.named_endpoint_density
#print axioms BRW.Simplified.Dimer.named_endpoint_density
#check @BRW.Simplified.Dimer.NamedTreeInventory.chart_injective
#print axioms BRW.Simplified.Dimer.NamedTreeInventory.chart_injective
#check @BRW.Simplified.Dimer.ordinary_forest_product
#print axioms BRW.Simplified.Dimer.ordinary_forest_product
#check @BRW.Simplified.Dimer.named_forest_density
#print axioms BRW.Simplified.Dimer.named_forest_density
#check @BRW.Simplified.Dimer.marked_forest_probability
#print axioms BRW.Simplified.Dimer.marked_forest_probability
#check @BRW.Simplified.Dimer.ForestDiagram.probability
#print axioms BRW.Simplified.Dimer.ForestDiagram.probability
#check @BRW.Simplified.Dimer.treeRejoinEquiv
#print axioms BRW.Simplified.Dimer.treeRejoinEquiv
#check @BRW.Simplified.Dimer.TreeRejoin.on_path
#print axioms BRW.Simplified.Dimer.TreeRejoin.on_path
#check @BRW.Simplified.Dimer.NamedForestInventory.rejoin_observation
#print axioms BRW.Simplified.Dimer.NamedForestInventory.rejoin_observation
#check @BRW.Simplified.Dimer.NamedForestInventory.rejoin_publicCut
#print axioms BRW.Simplified.Dimer.NamedForestInventory.rejoin_publicCut
#check @BRW.Simplified.Dimer.NamedForestInventory.pairing_density
#print axioms BRW.Simplified.Dimer.NamedForestInventory.pairing_density
#check @BRW.Simplified.Dimer.NamedForestInventory.physical_exchange
#print axioms BRW.Simplified.Dimer.NamedForestInventory.physical_exchange
#check @BRW.Simplified.Dimer.NamedForestInventory.public_exchange
#print axioms BRW.Simplified.Dimer.NamedForestInventory.public_exchange
#check @BRW.Simplified.Dimer.NamedForestInventory.rejoin_integral
#print axioms BRW.Simplified.Dimer.NamedForestInventory.rejoin_integral
#check @BRW.Simplified.Dimer.original_marked_pairing
#print axioms BRW.Simplified.Dimer.original_marked_pairing
#check @BRW.Simplified.Dimer.ray_gate_count
#print axioms BRW.Simplified.Dimer.ray_gate_count
#check @BRW.Simplified.Dimer.rayRootKeys_box
#print axioms BRW.Simplified.Dimer.rayRootKeys_box
#check @BRW.Simplified.Dimer.window_root_names_eq
#print axioms BRW.Simplified.Dimer.window_root_names_eq
#check @BRW.Simplified.Dimer.window_boundary_eq
#print axioms BRW.Simplified.Dimer.window_boundary_eq
#check @BRW.Simplified.Dimer.marked_boundary_integrals
#print axioms BRW.Simplified.Dimer.marked_boundary_integrals
#check @BRW.Simplified.Dimer.publicCutMeasure_ext
#print axioms BRW.Simplified.Dimer.publicCutMeasure_ext
#check @BRW.Simplified.Dimer.bounded_public_exchange
#print axioms BRW.Simplified.Dimer.bounded_public_exchange
#check @BRW.Simplified.Dimer.exhaust_ray_integral
#print axioms BRW.Simplified.Dimer.exhaust_ray_integral
#check @BRW.Merged.Sides.distinguish
#print axioms BRW.Merged.Sides.distinguish
#check @BRW.Merged.Sides.measurable_score
#print axioms BRW.Merged.Sides.measurable_score
#check @BRW.Merged.Sides.exchange_ae
#print axioms BRW.Merged.Sides.exchange_ae
#check @BRW.Merged.Sides.realize
#print axioms BRW.Merged.Sides.realize
#check @BRW.Merged.Sides.atom
#print axioms BRW.Merged.Sides.atom
#check @BRW.Merged.Sides.conditional
#print axioms BRW.Merged.Sides.conditional
#check @BRW.Merged.Sides.single
#print axioms BRW.Merged.Sides.single
#check @BRW.Merged.Good.candidates
#print axioms BRW.Merged.Good.candidates
#check @BRW.Merged.Good.find_side
#print axioms BRW.Merged.Good.find_side
#check @BRW.Merged.Good.recover_time
#print axioms BRW.Merged.Good.recover_time
#check @BRW.Merged.Regular.alpha_eq
#print axioms BRW.Merged.Regular.alpha_eq
#check @BRW.Merged.Regular.positive_side
#print axioms BRW.Merged.Regular.positive_side
#check @BRW.Merged.Network.graphBall
#print axioms BRW.Merged.Network.graphBall
#check @BRW.Merged.Network.connected_subset_ball
#print axioms BRW.Merged.Network.connected_subset_ball
#check @BRW.Merged.Good.side_connected
#print axioms BRW.Merged.Good.side_connected
#check @BRW.Merged.Good.side_in_ball
#print axioms BRW.Merged.Good.side_in_ball
#check @BRW.Merged.namedBoundary_eq
#print axioms BRW.Merged.namedBoundary_eq
#check @BRW.Merged.namedBoundary_card
#print axioms BRW.Merged.namedBoundary_card
#check @BRW.Merged.gamma_kappa
#print axioms BRW.Merged.gamma_kappa
#check @BRW.Merged.cutCurrent_eq
#print axioms BRW.Merged.cutCurrent_eq
#check @BRW.Merged.Regular.mean_eq
#print axioms BRW.Merged.Regular.mean_eq
#check @BRW.Merged.Uncrossed
#print axioms BRW.Merged.Uncrossed
#check @BRW.Merged.no_change_unretained
#print axioms BRW.Merged.no_change_unretained
#check @BRW.Merged.selected_flux_le
#print axioms BRW.Merged.selected_flux_le
#check @BRW.Merged.Regular.flux_eq
#print axioms BRW.Merged.Regular.flux_eq
#check @BRW.Merged.Regular.flux_le
#print axioms BRW.Merged.Regular.flux_le
#check @BRW.Merged.Good.reindex
#print axioms BRW.Merged.Good.reindex
#check @BRW.Merged.Good.retained_real
#print axioms BRW.Merged.Good.retained_real
#check @BRW.Merged.Regular.cost_integral
#print axioms BRW.Merged.Regular.cost_integral
#check @BRW.Merged.cost_mono
#print axioms BRW.Merged.cost_mono
#check @BRW.Merged.exhaust_cost
#print axioms BRW.Merged.exhaust_cost
#check @BRW.Merged.Regular.no_flow
#print axioms BRW.Merged.Regular.no_flow
#check @BRW.Merged.contactPairs
#print axioms BRW.Merged.contactPairs
#check @BRW.Merged.contact_count_eq
#print axioms BRW.Merged.contact_count_eq
#check @BRW.Merged.contact_pos
#print axioms BRW.Merged.contact_pos
#check @BRW.Merged.contacts_finite_ae
#print axioms BRW.Merged.contacts_finite_ae
#check @BRW.Merged.within_dimer
#print axioms BRW.Merged.within_dimer
#check @BRW.Merged.distance_three
#print axioms BRW.Merged.distance_three
#check @BRW.Merged.Contact.below
#print axioms BRW.Merged.Contact.below
#check @BRW.Merged.Contact.changed_subset
#print axioms BRW.Merged.Contact.changed_subset
#check @BRW.Merged.Contact.cutoff
#print axioms BRW.Merged.Contact.cutoff
#check @BRW.athreyaNeyHeightTail_proved
#print axioms BRW.athreyaNeyHeightTail_proved
#check @BRW.Merged.Bushes.paired
#print axioms BRW.Merged.Bushes.paired
#check @BRW.Merged.Bushes.data_law
#print axioms BRW.Merged.Bushes.data_law
#check @BRW.Merged.Bushes.data_marginal
#print axioms BRW.Merged.Bushes.data_marginal
#check @BRW.Merged.Bushes.data_independent
#print axioms BRW.Merged.Bushes.data_independent
#check @BRW.Merged.Bushes.present_iff
#print axioms BRW.Merged.Bushes.present_iff
#check @BRW.Merged.Bushes.independent
#print axioms BRW.Merged.Bushes.independent
#check @BRW.Merged.Scale.population_mean
#print axioms BRW.Merged.Scale.population_mean
#check @BRW.Merged.Scale.generation_zero
#print axioms BRW.Merged.Scale.generation_zero
#check @BRW.Merged.Scale.generation_pos
#print axioms BRW.Merged.Scale.generation_pos
#check @BRW.Merged.Contact.below_eq
#print axioms BRW.Merged.Contact.below_eq
#check @BRW.Merged.Contact.below_mean
#print axioms BRW.Merged.Contact.below_mean
#check @BRW.Merged.Contact.group_by_sum
#print axioms BRW.Merged.Contact.group_by_sum
#check @BRW.Merged.Contact.reciprocal_cubic
#print axioms BRW.Merged.Contact.reciprocal_cubic
#check @BRW.Merged.Contact.sum_far
#print axioms BRW.Merged.Contact.sum_far
#check @BRW.Merged.Contact.sum_heights
#print axioms BRW.Merged.Contact.sum_heights
#check @BRW.Merged.Contact.finite_sum
#print axioms BRW.Merged.Contact.finite_sum
#check @BRW.Merged.Contact.sum_linear
#print axioms BRW.Merged.Contact.sum_linear
#check @BRW.Merged.Contact.below_linear
#print axioms BRW.Merged.Contact.below_linear
#check @BRW.Merged.Contact.total_mean
#print axioms BRW.Merged.Contact.total_mean
#check @BRW.Merged.Contact.total_markov
#print axioms BRW.Merged.Contact.total_markov
#check @BRW.Merged.Contact.block_tail
#print axioms BRW.Merged.Contact.block_tail
#check @BRW.Merged.Contact.ceil_control
#print axioms BRW.Merged.Contact.ceil_control
#check @BRW.Merged.pattern
#print axioms BRW.Merged.pattern
#check @BRW.Merged.pattern_external
#print axioms BRW.Merged.pattern_external
#check @BRW.Merged.pattern_owner
#print axioms BRW.Merged.pattern_owner
#check @BRW.Merged.pattern_singleton
#print axioms BRW.Merged.pattern_singleton
#check @BRW.Merged.pattern_table_card
#print axioms BRW.Merged.pattern_table_card
#check @BRW.Merged.pattern_probability
#print axioms BRW.Merged.pattern_probability
#check @BRW.Merged.trial_words_injective
#print axioms BRW.Merged.trial_words_injective
#check @BRW.Merged.Uniform.width
#print axioms BRW.Merged.Uniform.width
#check @BRW.Merged.Uniform.unique
#print axioms BRW.Merged.Uniform.unique
#check @BRW.Merged.Uniform.draw
#print axioms BRW.Merged.Uniform.draw
#check @BRW.Merged.Uniform.empty_first
#print axioms BRW.Merged.Uniform.empty_first
#check @BRW.Merged.Uniform.law
#print axioms BRW.Merged.Uniform.law
#check @BRW.Merged.Uniform.joint
#print axioms BRW.Merged.Uniform.joint
#check @BRW.Merged.Uniform.at_entrance
#print axioms BRW.Merged.Uniform.at_entrance
#check @BRW.Merged.Uniform.output_preserving
#print axioms BRW.Merged.Uniform.output_preserving
#check @BRW.Merged.Uniform.empty
#print axioms BRW.Merged.Uniform.empty
#check @BRW.Merged.Uniform.event
#print axioms BRW.Merged.Uniform.event
#check @BRW.Merged.Uniform.event_free
#print axioms BRW.Merged.Uniform.event_free
#check @BRW.Merged.Uniform.finite_trials
#print axioms BRW.Merged.Uniform.finite_trials
#check @BRW.Merged.Uniform.independent
#print axioms BRW.Merged.Uniform.independent
#check @BRW.Merged.Uniform.trials
#print axioms BRW.Merged.Uniform.trials
#check @BRW.Merged.Uniform.free
#print axioms BRW.Merged.Uniform.free
#check @BRW.Merged.Uniform.frequency
#print axioms BRW.Merged.Uniform.frequency
#check @BRW.Merged.emptyMass_lower
#print axioms BRW.Merged.emptyMass_lower
#check @BRW.Merged.pattern_mass_lower
#print axioms BRW.Merged.pattern_mass_lower
#check @BRW.Merged.threshold_mass
#print axioms BRW.Merged.threshold_mass
#check @BRW.Merged.conditional_trials
#print axioms BRW.Merged.conditional_trials
#check @BRW.Merged.successful_free
#print axioms BRW.Merged.successful_free
#check @BRW.Merged.success_probability
#print axioms BRW.Merged.success_probability
#check @BRW.Merged.success_independent
#print axioms BRW.Merged.success_independent
#check @BRW.Merged.positive_density
#print axioms BRW.Merged.positive_density
#check @BRW.Merged.trials
#print axioms BRW.Merged.trials
#check @BRW.Merged.Uniform.counted_le
#print axioms BRW.Merged.Uniform.counted_le
#check @BRW.Merged.Uniform.block_lower
#print axioms BRW.Merged.Uniform.block_lower
#check @BRW.Merged.block_cs
#print axioms BRW.Merged.block_cs
#check @BRW.Merged.Uniform.grows
#print axioms BRW.Merged.Uniform.grows
#check @BRW.Merged.Uniform.contact_growth
#print axioms BRW.Merged.Uniform.contact_growth
#check @BRW.Merged.Uniform.convergence_growth
#print axioms BRW.Merged.Uniform.convergence_growth
#check @BRW.Merged.Uniform.eventually_large
#print axioms BRW.Merged.Uniform.eventually_large
#check @BRW.Merged.Uniform.growth_fatou
#print axioms BRW.Merged.Uniform.growth_fatou
#check @BRW.Merged.Uniform.convergence_block_tail
#print axioms BRW.Merged.Uniform.convergence_block_tail
#check @BRW.Merged.costs_diverge
#print axioms BRW.Merged.costs_diverge
#check @BRW.Merged.successful_edge
#print axioms BRW.Merged.successful_edge
#check @BRW.Merged.gamma_recurrent
#print axioms BRW.Merged.gamma_recurrent
#check @BRW.Merged.recurrence
#print axioms BRW.Merged.recurrence

set_option maxHeartbeats 0 in
run_cmd do
  let usage ← BRW.Merged.Verifier.checkRoutes BRW.Merged.Verifier.routes
  BRW.Merged.Verifier.locate usage [
    `BRW.main_merged,
    `BRW.Construction.main_merged,
    `BRW.Palomar.sampleLaw_eq,
    `BRW.Palomar.returnProb_eq,
    `BRW.Merged.firstReturn,
    `BRW.Merged.trace_dichotomy,
    `BRW.Merged.Network.flux_eq,
    `BRW.Merged.Network.unitFlow_iff_flux,
    `BRW.flow_merged,
    `BRW.Construction.flow_merged,
    `BRW.Palomar.onEdges_eq,
    `BRW.Palomar.unitFlow_at_edges,
    `BRW.Palomar.unitFlow_iff,
    `BRW.Palomar.energy_eq,
    `BRW.Palomar.resistance_eq,
    `BRW.Merged.OnTrace.measurable_bonds,
    `BRW.Merged.OnTrace.energy_measurable,
    `BRW.Merged.OnTrace.trace_only,
    `BRW.Merged.random_flow,
    `BRW.Merged.IsRandomUnit,
    `BRW.Merged.restrict_energy,
    `BRW.Merged.mean_resistance,
    `BRW.Merged.Network.connected_flow_criterion,
    `BRW.Merged.Network.resistance_eq,
    `BRW.Merged.Network.optimal_unit,
    `BRW.Merged.Network.optimal_energy,
    `BRW.Merged.Markov.return_one_iff,
    `BRW.Merged.Heat.gaussian_by_halves,
    `BRW.Merged.Heat.green_from_bands,
    `BRW.Merged.Heat.green_from_times,
    `BRW.Merged.green_two_sided,
    `BRW.Merged.green_convolution]
  BRW.Merged.Verifier.locate usage [
    `BRW.meanOccupation,
    `BRW.finite_particles_at_all_sites,
    `BRW.Merged.finite_boxes_and_escape,
    `BRW.Merged.endpoint_atom,
    `BRW.Merged.ordinary_atom,
    `BRW.Simplified.realLocalRecord_totalVariation,
    `BRW.Simplified.fullLocalRecord_totalVariation,
    `BRW.Simplified.allRadius_boxCount_uniformIntegrable,
    `BRW.Simplified.allRadius_spineTail_mean,
    `BRW.Merged.prefix_density,
    `BRW.Merged.signed_prefix,
    `BRW.Merged.density_L1,
    `BRW.Merged.Star.cutEquiv,
    `BRW.Merged.Star.slot_mass,
    `BRW.Merged.Star.leafweight,
    `BRW.Simplified.reversePrefix_inverse,
    `BRW.Simplified.reversePrefix_weight,
    `BRW.Shearer.bondLaw_contains,
    `BRW.Shearer.bondLaw_matching,
    `BRW.Merged.Star.added_probability,
    `BRW.Shearer.conditionedLaw_good,
    `BRW.Merged.Star.count_bound,
    `BRW.Merged.Star.projected_mass,
    `BRW.Merged.Star.observed_trace,
    `BRW.Merged.Star.pairlaw,
    `BRW.Merged.Star.outward_pairlaw,
    `BRW.Simplified.vacant_path_forest_pairlaw,
    `BRW.Simplified.two_sided_pairlaw,
    `BRW.Simplified.named_facing_pairlaw,
    `BRW.Merged.Star.endpoint_exchange,
    `BRW.Merged.Star.outward_exchange,
    `BRW.Merged.Star.exchange]
  BRW.Merged.Verifier.locate usage [
    `BRW.Cut.exchange_visits,
    `BRW.Merged.Star.endpoint_exchange_on,
    `BRW.Merged.Star.conditional_endpoint_exchange,
    `BRW.Merged.Star.finite_exchange,
    `BRW.Merged.Ports.local_exchange,
    `BRW.Merged.Star.occurrence_probability,
    `BRW.Merged.Star.endpoint_conditional,
    `BRW.Merged.Star.posterior_formula,
    `BRW.Merged.Star.conditional_law,
    `BRW.Merged.Star.Regular.event_mass,
    `BRW.Merged.Star.Regular.occurs,
    `BRW.Merged.Star.Regular.joint_eq,
    `BRW.Merged.Star.Regular.no_edge,
    `BRW.Merged.Star.Regular.mean_eq,
    `BRW.Merged.Star.Regular.flux_le,
    `BRW.Merged.Star.Spine.interval,
    `BRW.Merged.Star.Spine.flux_le,
    `BRW.Merged.Network.segment,
    `BRW.Merged.Star.Regular.segment,
    `BRW.Merged.Regular.segment,
    `BRW.Merged.Network.pairing,
    `BRW.Merged.Star.Regular.middle,
    `BRW.Merged.Star.intensity_eq,
    `BRW.Merged.Star.Spine.reindex,
    `BRW.Ord.survival_radius,
    `BRW.Merged.Tree.survival_quadratic,
    `BRW.Merged.Tree.inverse_survival_step,
    `BRW.Ord.cube_hit_mass,
    `BRW.Merged.Star.endpoint_energy,
    `BRW.Merged.Star.segment_energy,
    `BRW.Merged.Star.strict_energy,
    `BRW.Merged.Star.strict_comparison]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Star.segment_comparison,
    `BRW.Merged.Star.segment_fatou,
    `BRW.Merged.Star.annular_limit,
    `BRW.Merged.Star.remove_radius,
    `BRW.Simplified.starCut_of_visits,
    `BRW.Merged.direct_cs,
    `BRW.Merged.projected_unit,
    `BRW.Simplified.projected_bond_current,
    `BRW.Simplified.shiftHeight,
    `BRW.Simplified.shiftLaw,
    `BRW.Simplified.shiftedSite,
    `BRW.Simplified.displacedStep,
    `BRW.Simplified.displacedStep_eq_signed_route,
    `BRW.Simplified.meanRoutedCrossing_le_use,
    `BRW.Simplified.routeUse_row,
    `BRW.Merged.route_support,
    `BRW.Merged.column_bound,
    `BRW.Simplified.routeUse_column_of_draw,
    `BRW.Simplified.conditionalSpineFlow_eq_displacedCurrent,
    `BRW.Merged.displaced_bound,
    `BRW.Merged.total_routed_cost_ae,
    `BRW.Merged.point_visits,
    `BRW.Ord.visits_second,
    `BRW.Ord.point_hit,
    `BRW.Ord.green_square_le,
    `BRW.Simplified.MissingBondTail,
    `BRW.Simplified.missingBondTail,
    `BRW.Simplified.forestHoleTail,
    `BRW.Simplified.missingBondTail_of_forest,
    `BRW.Simplified.bondHit_lower,
    `BRW.Simplified.oneTree_round,
    `BRW.Merged.energy_in_shell]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.shell_balance,
    `BRW.Merged.shell_large,
    `BRW.Merged.scale_absorb,
    `BRW.Merged.shell_small,
    `BRW.Simplified.shell_energy_scale_parts,
    `BRW.Merged.walk_moments,
    `BRW.Simplified.spineVisitTail_moment,
    `BRW.Merged.conditional_visits,
    `BRW.Merged.integrable_joint_visits,
    `BRW.Merged.gammaNet,
    `BRW.Merged.transfer,
    `BRW.Merged.transfer_ae,
    `BRW.Simplified.Dimer.weight,
    `BRW.Simplified.Dimer.rootedWeight_configuration_sum,
    `BRW.Simplified.Dimer.rootedWeight_eq,
    `BRW.Simplified.Dimer.rootedWeight_le_factorial,
    `BRW.Simplified.Dimer.coefficients,
    `BRW.Simplified.Dimer.coefficients_of_entrance,
    `BRW.Simplified.Dimer.coefficients_of_deletion,
    `BRW.Merged.empty_coefficient,
    `BRW.Merged.emptyMass_exact,
    `BRW.Simplified.Dimer.rooted_deletion,
    `BRW.Simplified.Dimer.exists_rooted_deletion,
    `BRW.Simplified.Dimer.deletion_of_entrance,
    `BRW.Simplified.Dimer.infinite_ray_exchange,
    `BRW.Merged.conditional_uniform,
    `BRW.Merged.bond_exchange_ae,
    `BRW.Merged.Regular.intensity_formula,
    `BRW.Merged.Ports.product,
    `BRW.Merged.Ports.marked_shape,
    `BRW.Simplified.Dimer.marked_configuration_product,
    `BRW.Simplified.Dimer.marked_join_ratio]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.Dimer.marked_path_forest_pairlaw,
    `BRW.Merged.Uniform.series_diverges,
    `BRW.Merged.Uniform.diverges,
    `BRW.Merged.Uniform.projected,
    `BRW.Merged.free_boundary_diverges,
    `BRW.Merged.contact_costs_diverge,
    `BRW.Merged.boundary_le_contacts,
    `BRW.Merged.boundary_le_contacts_ae,
    `BRW.Merged.count_card,
    `BRW.Merged.Contact.real_block_tail,
    `BRW.Merged.Contact.tight,
    `BRW.Merged.contacts_in_block_tail,
    `BRW.Simplified.contacts_in_block_nat,
    `BRW.Simplified.contacts_in_block,
    `BRW.CriticalOffspring,
    `BRW.centeredSecondMoment,
    `BRW.Cut.leaf_probability_pos,
    `BRW.Colonies.exists_bud_offspring_count,
    `BRW.ordinaryLaw_independent,
    `BRW.Merged.Words.is_tree,
    `BRW.Merged.Tree.gf_strict,
    `BRW.Merged.Tree.gf_deriv,
    `BRW.Merged.Tree.pgf_above,
    `BRW.Merged.Tree.survival_zero,
    `BRW.Merged.Tree.survival_succ,
    `BRW.Merged.Tree.survival_antitone,
    `BRW.Merged.Tree.survival_limit,
    `BRW.Recurrence.ordinaryTree_finite_ae,
    `BRW.CriticalOffspring.markedLaw_size,
    `BRW.CriticalOffspring.mark_uniform_given_size,
    `BRW.ordinaryLaw_sideFields,
    `BRW.side_child_ordinaryTree]
  BRW.Merged.Verifier.locate usage [
    `BRW.existsUnique_bush,
    `BRW.Recurrence.kesten_bushes_finite_ae,
    `BRW.Merged.Tree.unique_ray,
    `BRW.Merged.Words.Child.depth,
    `BRW.Merged.Words.length_lower,
    `BRW.Merged.Words.prefix_distance,
    `BRW.Merged.Words.signed_adj,
    `BRW.Merged.Words.across_distance,
    `BRW.Merged.Scale.spine_component,
    `BRW.Merged.Scale.bush_component,
    `BRW.Merged.Tree.survival_ratio,
    `BRW.Merged.Tree.conditioned_prefix,
    `BRW.Merged.Tree.factor_limit,
    `BRW.Merged.Tree.tip_mass,
    `BRW.Merged.Tree.kesten_mass,
    `BRW.Merged.Tree.conditioned_limit,
    `BRW.Merged.Tree.record_eq,
    `BRW.Merged.Tree.event_le,
    `BRW.Merged.Tree.uniform_error,
    `BRW.Merged.Tree.survival_totalVariation,
    `BRW.edgeSteps_independent,
    `BRW.edgeStep_mass,
    `BRW.position_child,
    `BRW.Merged.spine_marginal,
    `BRW.Merged.spine_directions_law,
    `BRW.Merged.spine_increment,
    `BRW.Simplified.spine_two_times,
    `BRW.particleLocalTime,
    `BRW.spatialTrace,
    `BRW.traceRoot_reachable,
    `BRW.Merged.traceNet_step,
    `BRW.Merged.firstReturn_eq]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.measurable_firstReturn,
    `BRW.Merged.binaryMass,
    `BRW.Merged.binary_mean,
    `BRW.Merged.binary_variance,
    `BRW.Merged.binary,
    `BRW.Merged.Thin.line_mem,
    `BRW.Merged.Thin.line_steps,
    `BRW.Merged.Thin.volume_mean,
    `BRW.Merged.Thin.ramp_test,
    `BRW.Merged.Thin.transient_growth,
    `BRW.Merged.Thin.line_recurrent,
    `BRW.Merged.rare_branching,
    `BRW.Merged.Network,
    `BRW.Merged.Network.step,
    `BRW.Merged.Network.step_integral,
    `BRW.Merged.traceNet,
    `BRW.Merged.traceInfResistance,
    `BRW.Merged.measurable_traceInfResistance,
    `BRW.Merged.Network.same_iff,
    `BRW.Merged.Network.same_graph,
    `BRW.Merged.Network.SimpleLabels,
    `BRW.Merged.Network.Forest.labels,
    `BRW.Merged.Network.SimpleLabels.erase,
    `BRW.Merged.Network.forest_iff,
    `BRW.Merged.Network.tree_iff,
    `BRW.Merged.Network.Tree.path_iff,
    `BRW.Merged.Network.Tree.unique_path,
    `BRW.Merged.Network.Tree.edge_side,
    `BRW.Merged.Network.Tree.cut,
    `BRW.Merged.Network.Separates.join,
    `BRW.Merged.Network.rejoin_sum,
    `BRW.Merged.Network.forest_exchange]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Network.kirchhoff,
    `BRW.Merged.Network.kirchhoff_count,
    `BRW.Merged.Network.resistance_eq_mean_cost,
    `BRW.Merged.Network.trees_nonempty,
    `BRW.Merged.Network.treeTotal_pos,
    `BRW.Merged.Network.treePMF,
    `BRW.Merged.Network.treePMF_uniform,
    `BRW.Merged.Network.tree_expectation,
    `BRW.Merged.Network.expected_cost,
    `BRW.Merged.Network.expected_uniform_cost,
    `BRW.Merged.Network.boundaryLabels,
    `BRW.Merged.Network.boundary_card,
    `BRW.Merged.Network.preimage_card,
    `BRW.Merged.Network.deleted,
    `BRW.Merged.Network.deleted_uniform,
    `BRW.Recurrence.spatial_spine_root_sides_finite_ae,
    `BRW.Merged.Scale.edgeDistance,
    `BRW.Merged.Scale.atScale,
    `BRW.Merged.Scale.atScale_iff,
    `BRW.Merged.Scale.dist_across,
    `BRW.Merged.Scale.to_spine,
    `BRW.Merged.Scale.displacement_graph,
    `BRW.Merged.Scale.rootPart_iff,
    `BRW.Merged.Scale.particles,
    `BRW.Merged.Scale.particle_indicator,
    `BRW.Merged.Scale.finite_particles,
    `BRW.Merged.Scale.sideSize_card,
    `BRW.Merged.Scale.nearby,
    `BRW.Merged.Scale.pairs_indicator,
    `BRW.Merged.Scale.finite_nearby,
    `BRW.Merged.Scale.scalePairs_card,
    `BRW.Merged.Scale.onSide_iff]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Scale.unique_index,
    `BRW.Merged.Scale.card_band,
    `BRW.Merged.Scale.sideSize_mean,
    `BRW.Merged.Scale.displacement,
    `BRW.Merged.Scale.short_probability,
    `BRW.Merged.Scale.pairs_given_tree,
    `BRW.Merged.Scale.pairs_mean,
    `BRW.Merged.Scale.length_bounds,
    `BRW.Merged.Scale.mass_lower,
    `BRW.Merged.Scale.mass_upper,
    `BRW.Merged.Scale.scale_order,
    `BRW.Merged.Scale.reciprocal_exponents,
    `BRW.CriticalOffspring.mean_extraChildren_at,
    `BRW.Merged.depth_lower,
    `BRW.Merged.infinite_neighbour_mean,
    `BRW.Merged.Low.window,
    `BRW.Merged.Low.first,
    `BRW.Merged.Low.square_rows,
    `BRW.Merged.Low.cumulative_le,
    `BRW.Merged.Low.triangular,
    `BRW.Merged.Low.second,
    `BRW.Merged.Low.supported_cs,
    `BRW.Merged.Low.window_hit,
    `BRW.Merged.Low.uniform_budget,
    `BRW.Merged.Low.lower_window,
    `BRW.Merged.Low.diffusive_hit,
    `BRW.Merged.Low.weights_diverge,
    `BRW.Merged.Low.divergence,
    `BRW.Merged.Low.split,
    `BRW.Merged.Low.input_law,
    `BRW.Merged.Low.ray_marginal,
    `BRW.Merged.Low.tight_path]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Low.available_pos,
    `BRW.Merged.Low.reaches_le,
    `BRW.Merged.Low.trial_le,
    `BRW.Merged.Low.trial_divergence,
    `BRW.Merged.Low.infinitely_many,
    `BRW.Merged.Low.successful_trials,
    `BRW.Merged.Low.side_position,
    `BRW.Merged.Low.successful_vertex,
    `BRW.Merged.Low.particle_recurrence,
    `BRW.Merged.Low.particle_threshold,
    `BRW.Merged.WalkTrace.restart,
    `BRW.Merged.WalkTrace.hit_average,
    `BRW.Merged.WalkTrace.hit_mean_limit,
    `BRW.Merged.WalkTrace.exists_fades,
    `BRW.Merged.WalkTrace.hit_le,
    `BRW.Merged.WalkTrace.Fades.eventually_small,
    `BRW.Merged.WalkTrace.Excessive.identity,
    `BRW.Merged.WalkTrace.Excessive.mean,
    `BRW.Merged.WalkTrace.Fades.capped_excessive,
    `BRW.Merged.WalkTrace.Fades.large,
    `BRW.Merged.WalkTrace.Fades.small,
    `BRW.Merged.WalkTrace.Fades.estimate,
    `BRW.Merged.WalkTrace.Fades.tests,
    `BRW.Merged.Network.away,
    `BRW.Merged.Network.BoundedTests.no_flow,
    `BRW.Merged.WalkTrace.keys_inj,
    `BRW.Merged.WalkTrace.first,
    `BRW.Merged.WalkTrace.Escapes.incident,
    `BRW.Merged.WalkTrace.mem_neighbors,
    `BRW.Merged.WalkTrace.distinct,
    `BRW.Merged.WalkTrace.step,
    `BRW.Merged.WalkTrace.cost_le]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.WalkTrace.bounded,
    `BRW.Merged.WalkTrace.Recurrent,
    `BRW.Merged.WalkTrace.recurrence,
    `BRW.Merged.WalkTrace.chain_trace,
    `BRW.Merged.WalkTrace.hit_positive,
    `BRW.Merged.WalkTrace.network_trace,
    `BRW.Merged.Network.Expansion.energy,
    `BRW.Merged.Network.Expansion.between,
    `BRW.Merged.Network.Expansion.resistance,
    `BRW.Merged.Network.inclusion,
    `BRW.Merged.Network.edge_inclusion,
    `BRW.Merged.Network.Expansion.edge,
    `BRW.Merged.Network.tilt_forced,
    `BRW.Merged.Network.tilt_inclusion,
    `BRW.Merged.Network.Expansion.inclusion,
    `BRW.Merged.Network.induced,
    `BRW.Merged.Network.expand,
    `BRW.Merged.UST.pattern,
    `BRW.Merged.UST.difference,
    `BRW.Merged.UST.limit,
    `BRW.Merged.UST.record,
    `BRW.Merged.UST.probability,
    `BRW.Merged.UST.uniform,
    `BRW.Merged.UST.monotone,
    `BRW.Merged.UST.Grows.inclusion,
    `BRW.Merged.UST.exhaustion_limit,
    `BRW.Merged.UST.forget_forest,
    `BRW.Merged.UST.hit_cut,
    `BRW.Merged.UST.Converges.avoid,
    `BRW.Merged.UST.Converges.forest,
    `BRW.Merged.UST.Converges.cross,
    `BRW.Merged.UST.SpanningForest]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.UST.Converges.support,
    `BRW.Merged.UST.lattice,
    `BRW.Merged.UST.rectangle_connected,
    `BRW.Merged.UST.cubes_grow,
    `BRW.Merged.UST.uniformBox,
    `BRW.Merged.UST.uniform_spanning_forest,
    `BRW.Merged.Network.Pairable,
    `BRW.Merged.Network.inner,
    `BRW.Merged.Network.energy_sum,
    `BRW.Merged.Network.energy_inner,
    `BRW.Merged.Network.finite_pair,
    `BRW.Merged.Network.weighted_cs,
    `BRW.Merged.Network.inner_sq_le,
    `BRW.Merged.Network.supported_pair,
    `BRW.Merged.Network.current_inner,
    `BRW.Merged.Network.killed_inner,
    `BRW.Merged.Network.finite_voltage,
    `BRW.Merged.Network.sum_by_parts,
    `BRW.Merged.Network.source_limit,
    `BRW.Merged.Network.local_dirichlet_le,
    `BRW.Merged.Network.limiting_dirichlet_le,
    `BRW.Merged.Network.escape_probability,
    `BRW.Merged.Network.lower_bound,
    `BRW.Merged.Markov.first_step,
    `BRW.Merged.Network.hitProb_harmonic,
    `BRW.Merged.Network.leave_finite,
    `BRW.Merged.Network.exitsFirst_iff,
    `BRW.Merged.Network.killed_source,
    `BRW.Merged.Network.killed_zero,
    `BRW.Merged.Network.killed_harmonic,
    `BRW.Merged.Network.killed_energy,
    `BRW.Merged.Network.finiteCapacity_exit]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Network.finite_capacity_bound,
    `BRW.Merged.Network.exists_exhaustion,
    `BRW.Merged.Network.escape_decreases,
    `BRW.Merged.Network.spatial_limit,
    `BRW.Merged.Network.killed_limit,
    `BRW.Merged.Network.normalized_limit,
    `BRW.Merged.Network.normalized_energy,
    `BRW.Merged.Network.normalized_div,
    `BRW.Merged.Network.spatialFlow_unit,
    `BRW.Merged.Network.energy_limit,
    `BRW.Merged.Network.spatialFlow_energy,
    `BRW.Merged.Network.spatial_flow_criterion,
    `BRW.Merged.Network.Path.unit,
    `BRW.Merged.Network.path_mean,
    `BRW.Merged.Network.conditional_unit,
    `BRW.Merged.Network.UnitFlow.cut_bound,
    `BRW.Merged.Network.cut_equality,
    `BRW.Merged.Network.UnitFlow.nash_williams,
    `BRW.Merged.Network.join_mass,
    `BRW.Merged.Network.total_cross,
    `BRW.Merged.Network.boundary_conductance,
    `BRW.Merged.Network.forest_cut_pos,
    `BRW.Merged.Network.deleted_eq,
    `BRW.Merged.Network.deleted_conditional,
    `BRW.Merged.Triangle.all_forests,
    `BRW.Merged.Triangle.total,
    `BRW.Merged.Triangle.probabilities,
    `BRW.Merged.Triangle.currents,
    `BRW.Merged.Triangle.energy,
    `BRW.Merged.gaussian_upper,
    `BRW.Merged.gaussian_lower,
    `BRW.Merged.graph_le_max]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Heat.gaussian,
    `BRW.Merged.Heat.point_upper,
    `BRW.Merged.Heat.time,
    `BRW.Merged.Heat.paths_apply,
    `BRW.Merged.Heat.coordinate_position,
    `BRW.Merged.Heat.conditional_paths,
    `BRW.Merged.Heat.count_event,
    `BRW.Merged.Heat.given_counts,
    `BRW.Merged.Heat.schedule_kernel,
    `BRW.Merged.Heat.one_upper,
    `BRW.Merged.Heat.binomial,
    `BRW.Merged.Heat.schedule_tail,
    `BRW.Merged.Heat.typical_upper,
    `BRW.Merged.Heat.atypical_upper,
    `BRW.Merged.Heat.schedule_sup,
    `BRW.Merged.Heat.step_average,
    `BRW.Merged.Heat.tilt_step,
    `BRW.Merged.Heat.tilt_walk,
    `BRW.Merged.Heat.tilt_event,
    `BRW.Merged.Heat.tilt_tail,
    `BRW.Merged.Heat.walk_tail,
    `BRW.Merged.Heat.split_walk,
    `BRW.Merged.Heat.half_tail,
    `BRW.Merged.Heat.half_point,
    `BRW.Merged.Heat.tail_le,
    `BRW.Merged.Heat.large_times,
    `BRW.Merged.Heat.spatial_exp,
    `BRW.Merged.Heat.spatial_uniform,
    `BRW.Merged.Heat.dyadic,
    `BRW.Merged.Heat.time_cover,
    `BRW.Merged.Heat.typical_half,
    `BRW.Merged.Heat.counts_realized]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Heat.parity_suffix,
    `BRW.Merged.Heat.parity_injection,
    `BRW.Merged.Heat.corrected_card,
    `BRW.Merged.Heat.corrected_probability,
    `BRW.Merged.Heat.diffusive,
    `BRW.Merged.Heat.one_lower,
    `BRW.Merged.Heat.schedule_lower,
    `BRW.Merged.Heat.schedule_heat,
    `BRW.Merged.Heat.admissible,
    `BRW.Merged.Heat.lower_band,
    `BRW.Merged.green_time_split,
    `BRW.Merged.Heat.tail_eq,
    `BRW.Merged.heat_tail_bound,
    `BRW.Ord.manyToOne,
    `BRW.Ord.visits_mean,
    `BRW.Ord.firstEntrance_mean,
    `BRW.Ord.history_subtree_law,
    `BRW.Ord.markedEntrantsBy_mean,
    `BRW.Merged.Walk.hit_sup,
    `BRW.Merged.Walk.stopped_mean,
    `BRW.Merged.Walk.marked_mean,
    `BRW.Merged.Walk.descendant_bound,
    `BRW.generationMean,
    `BRW.CriticalOffspring.mean_extraChildren,
    `BRW.occupation_kernel_identity,
    `BRW.srwGPG_eq_time_sum,
    `BRW.Simplified.truncateSpine,
    `BRW.Merged.endpoint_count,
    `BRW.Merged.endpoint_finite,
    `BRW.Simplified.endpointMeasure_univ,
    `BRW.Simplified.finiteSpineLaw_isProbability,
    `BRW.Simplified.annulusGreen_quadratic_of_five_le]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.annulusGreen_ratio_bounded_of_five_le,
    `BRW.Simplified.annulusGreen_ratio_tendsto_of_five_le,
    `BRW.Merged.Boundary.layer_card,
    `BRW.Merged.Boundary.layers,
    `BRW.Merged.Boundary.far,
    `BRW.Merged.Boundary.translation,
    `BRW.Merged.Boundary.as_sum,
    `BRW.Merged.Boundary.linear_error,
    `BRW.Merged.Boundary.annulus_card,
    `BRW.Merged.Boundary.quadratic,
    `BRW.Merged.Boundary.ratio,
    `BRW.Merged.reaches_prefix_ae,
    `BRW.Simplified.prefix_totalVariation_of_five_le,
    `BRW.Simplified.Local.withNeighbours,
    `BRW.Simplified.finiteSpineTail_mean,
    `BRW.Simplified.omittedVisits_mean_tendsto_zero,
    `BRW.Simplified.spatialWindow_totalVariation,
    `BRW.Merged.window_marks,
    `BRW.Merged.count_UI,
    `BRW.Merged.local_sum_limit,
    `BRW.Simplified.reversePrefix_degree,
    `BRW.Simplified.reversePrefix_sites,
    `BRW.Simplified.jointCut_particles,
    `BRW.Simplified.jointCut_degrees,
    `BRW.nameLaw,
    `BRW.names_independent,
    `BRW.name_uniform,
    `BRW.names_injective_ae,
    `BRW.Simplified.vacantNetwork,
    `BRW.Simplified.VacantNetwork.mem_required,
    `BRW.Simplified.vacantSpineStar,
    `BRW.Simplified.original_true_pair]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.endpoint_randomization_preserving,
    `BRW.Simplified.endpoint_observe,
    `BRW.Simplified.vacantRayTest_transport,
    `BRW.Merged.Star.pair_count,
    `BRW.Merged.Star.partner_bound,
    `BRW.Merged.Star.alternating_eq,
    `BRW.Shearer.F_succ_left,
    `BRW.Shearer.F_succ_right,
    `BRW.Merged.Star.positive_deletion,
    `BRW.Shearer.sum_containing,
    `BRW.Shearer.bondLaw,
    `BRW.Shearer.conditionedLaw_probability,
    `BRW.Shearer.independentCompletions_indep,
    `BRW.Shearer.independentCompletions_good,
    `BRW.treeRandomization_good,
    `BRW.Merged.Words.true_spanning,
    `BRW.Merged.Words.child_iff_true,
    `BRW.Merged.Words.true_adj,
    `BRW.Merged.Words.kesten_true_tree,
    `BRW.Merged.Star.Realized.geometry,
    `BRW.Merged.Star.net,
    `BRW.Merged.Words.root_component,
    `BRW.Merged.Words.retained_closed,
    `BRW.Merged.Words.finite_component,
    `BRW.Merged.Words.infinite_component,
    `BRW.Merged.Star.outward_direction,
    `BRW.Merged.Star.measurable_outward,
    `BRW.Simplified.public_crossing_leaves,
    `BRW.Simplified.crossing_prefixes,
    `BRW.Shearer.conditionedLaw_adjoin,
    `BRW.Simplified.joinedPairLaw_density,
    `BRW.Simplified.sharedPairScore_boundary]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Star.boundary_average,
    `BRW.Merged.Ports.address_injective,
    `BRW.Merged.Ports.true_pair,
    `BRW.Merged.Ports.short_preserving,
    `BRW.Merged.Ports.long_preserving,
    `BRW.Merged.Ports.same_side,
    `BRW.Merged.Ports.same_edge,
    `BRW.Merged.Ports.beyond_same,
    `BRW.Merged.Ports.Complete.agree,
    `BRW.Merged.Ports.Agree.compare,
    `BRW.Merged.Ports.eventual_complete,
    `BRW.Merged.Ports.measurable_out,
    `BRW.Merged.Ports.window_cap,
    `BRW.Merged.Ports.WindowTest.average,
    `BRW.Merged.Ports.WindowTest.pathwise,
    `BRW.Merged.Ports.native_cross,
    `BRW.Merged.Ports.native_kappa,
    `BRW.Merged.Ports.WindowTest.total,
    `BRW.Merged.Ports.WindowTest.square,
    `BRW.Merged.Annular.visits_square_finite,
    `BRW.Merged.Annular.bounded_square,
    `BRW.Merged.Annular.Early.slice,
    `BRW.Merged.Annular.Early.limit,
    `BRW.Merged.Annular.Stable.error_bound,
    `BRW.Merged.Annular.Stable.limit,
    `BRW.Merged.Annular.earlySum_early,
    `BRW.Merged.Annular.earlySum_eq,
    `BRW.Merged.Ports.WindowTest.stabilize,
    `BRW.Merged.Ports.endpointMean_eq,
    `BRW.Merged.Ports.WindowTest.limit,
    `BRW.Merged.Star.in_window_iff,
    `BRW.Merged.Star.Spine.level_lt]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Ports.WindowTest.exchange,
    `BRW.Merged.Ports.exchange_cylinder,
    `BRW.Merged.Ports.generators_pi,
    `BRW.Merged.Ports.fibre,
    `BRW.Merged.Ports.recover,
    `BRW.Merged.Ports.version,
    `BRW.Merged.Ports.determined,
    `BRW.Merged.Star.subsets_countable,
    `BRW.Merged.Star.Geometry.crossing_finite,
    `BRW.Merged.Star.Regular.atoms,
    `BRW.Merged.Star.Regular.atomic_mean,
    `BRW.Merged.Star.Regular.boundary_mean,
    `BRW.Merged.Star.selections,
    `BRW.Merged.Star.occurrence_le_one,
    `BRW.Merged.Star.sides_strict,
    `BRW.Merged.Star.posterior_data,
    `BRW.Merged.Ports.reads_joint,
    `BRW.Merged.Ports.joint_bounded,
    `BRW.Merged.Ports.joint_capped,
    `BRW.Merged.Star.Realized.bounded_finite,
    `BRW.Merged.Star.regular,
    `BRW.Merged.Star.box,
    `BRW.Merged.Star.window,
    `BRW.Merged.Star.beyond_mono,
    `BRW.Merged.Star.Spine.step_sum,
    `BRW.Merged.Network.combination_zero,
    `BRW.Merged.Network.energy_combination,
    `BRW.Merged.Network.combination_inner,
    `BRW.Merged.Network.segment_sq,
    `BRW.Merged.Star.Regular.expected,
    `BRW.Merged.Tree.branchProb,
    `BRW.Merged.Tree.branchProb_pos]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Walk.capped_mean,
    `BRW.Ord.hitBy_sphere_le,
    `BRW.Ord.radius_double_le,
    `BRW.Merged.Walk.doubling,
    `BRW.Merged.Walk.harmonic,
    `BRW.Merged.Walk.capped_green,
    `BRW.Merged.Walk.green_after_time,
    `BRW.Merged.Walk.green_entry,
    `BRW.Merged.Walk.hit_bound,
    `BRW.Merged.Walk.integer_radius,
    `BRW.Merged.Walk.small_cube,
    `BRW.Merged.Walk.cube_first,
    `BRW.Merged.Walk.stopped_cube,
    `BRW.Merged.Walk.integer_cube_bound,
    `BRW.Merged.Capacity.visitsSet,
    `BRW.Merged.Capacity.hit,
    `BRW.Merged.Capacity.children,
    `BRW.Merged.Capacity.enters_mean,
    `BRW.Merged.Capacity.deficit,
    `BRW.Merged.Capacity.avg_le,
    `BRW.Merged.Capacity.quadratic,
    `BRW.Merged.Capacity.charge_decay,
    `BRW.Merged.Capacity.potential_finite,
    `BRW.Merged.Capacity.resolvent,
    `BRW.Merged.Capacity.representation,
    `BRW.Merged.Capacity.branchingCapacity,
    `BRW.Merged.Capacity.has_sum,
    `BRW.Merged.Capacity.capacity_limit,
    `BRW.Merged.Capacity.center,
    `BRW.Merged.Capacity.capacity_nonneg,
    `BRW.Merged.Capacity.capacity_mono,
    `BRW.Merged.Capacity.capacity_pos]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Capacity.distant_set,
    `BRW.Merged.Capacity.far,
    `BRW.Merged.Capacity.gradient,
    `BRW.Merged.Capacity.difference,
    `BRW.Merged.Capacity.ratio_error,
    `BRW.Merged.Capacity.ratio,
    `BRW.Merged.Capacity.fixed_bound,
    `BRW.Merged.Capacity.three,
    `BRW.Merged.Capacity.g_square,
    `BRW.Merged.Capacity.g_convolution,
    `BRW.Merged.Capacity.vanishing,
    `BRW.Merged.Capacity.moving_sum,
    `BRW.Merged.Capacity.summable_charge,
    `BRW.Merged.Capacity.summable_potential,
    `BRW.Merged.Capacity.potential_limit,
    `BRW.Merged.Capacity.translated_visits,
    `BRW.Merged.Capacity.translate_green,
    `BRW.Merged.Capacity.translate_capacity,
    `BRW.Merged.Capacity.uniform_finite,
    `BRW.Merged.Capacity.Exterior.compare,
    `BRW.Merged.Capacity.Exterior.P_real,
    `BRW.Merged.Capacity.Exterior.P_green,
    `BRW.Merged.Capacity.Exterior.translate,
    `BRW.Merged.Capacity.Exterior.duality,
    `BRW.Merged.Capacity.Exterior.upper_test,
    `BRW.Merged.Capacity.Exterior.uniform_ratio,
    `BRW.Merged.Capacity.Exterior.step_gradient,
    `BRW.Merged.Capacity.Exterior.mask_zero,
    `BRW.Merged.Capacity.Exterior.mask_one,
    `BRW.Merged.Capacity.Exterior.mask_bounds,
    `BRW.Merged.Capacity.Exterior.gap,
    `BRW.Merged.Capacity.Exterior.upper]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Capacity.Exterior.mean_le_hit,
    `BRW.Merged.Capacity.Exterior.abs_defect,
    `BRW.Merged.Capacity.Exterior.radial,
    `BRW.Merged.Capacity.Exterior.kernel_sum,
    `BRW.Merged.Capacity.Exterior.scaled_correction,
    `BRW.Merged.Capacity.Exterior.equation,
    `BRW.Merged.Capacity.Exterior.potential_eq,
    `BRW.Merged.Capacity.Exterior.positive_case,
    `BRW.Merged.Capacity.Exterior.barrier_test,
    `BRW.Merged.Capacity.Exterior.suppress,
    `BRW.Merged.Capacity.Exterior.coefficient,
    `BRW.Merged.Capacity.Exterior.lower,
    `BRW.Merged.Capacity.shifted_ball,
    `BRW.Merged.Capacity.ball_capacity,
    `BRW.Merged.Region.count_mean,
    `BRW.Merged.Region.set_second,
    `BRW.Merged.Region.set_cs,
    `BRW.Merged.Region.convolution_bound,
    `BRW.Merged.Region.three_green,
    `BRW.Merged.Region.quadratic_bound,
    `BRW.Merged.Region.cube_mass_lower,
    `BRW.Merged.Region.cube_hit_lower,
    `BRW.Merged.Region.distant_integer_upper,
    `BRW.Merged.Region.distant_cube,
    `BRW.Merged.Region.two_sided_five,
    `BRW.Merged.Star.Spine.edge_injective,
    `BRW.Merged.Star.bounded_posterior,
    `BRW.Merged.Star.Spine.exterior,
    `BRW.Merged.Star.Spine.current_bound,
    `BRW.Merged.Star.Spine.eventually_full,
    `BRW.Merged.Star.Regular.full_mean,
    `BRW.Merged.Star.mean_tendsto]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Star.Regular.supported,
    `BRW.Merged.Star.Regular.middle_charge,
    `BRW.Merged.Star.Regular.exhaust,
    `BRW.Merged.Star.Regular.upper,
    `BRW.Merged.Star.to_spine,
    `BRW.Merged.Star.pooled_beyond,
    `BRW.Merged.Star.tip_bound,
    `BRW.Merged.Star.join_hit,
    `BRW.Merged.Star.pooled_finite_pos,
    `BRW.Merged.Star.weighted_join,
    `BRW.Merged.Star.charge_forest_le,
    `BRW.Merged.Star.strict_moment_identity,
    `BRW.Merged.Star.strict_moment_bound,
    `BRW.Merged.Star.charge_given_tree,
    `BRW.Merged.Star.endpoint_cost,
    `BRW.Merged.Star.annular_cost,
    `BRW.Merged.Star.charge_test,
    `BRW.Merged.Star.finite_radius_cost,
    `BRW.Merged.Mixture.mass,
    `BRW.Merged.Mixture.mean,
    `BRW.Merged.Mixture.variance,
    `BRW.Merged.Mixture.biased_sum,
    `BRW.Merged.Mixture.infinite_second,
    `BRW.Merged.Mixture.example_law,
    `BRW.Simplified.missingEndpoints_observed,
    `BRW.Simplified.height_le_add_dist,
    `BRW.Merged.height_lipschitz,
    `BRW.Simplified.present_inside_height,
    `BRW.Merged.axis_start,
    `BRW.Merged.axis_finish,
    `BRW.Merged.axis_step,
    `BRW.Merged.uses_axis]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.axis_card,
    `BRW.Merged.route_length,
    `BRW.Simplified.shiftedSite_zero,
    `BRW.Simplified.radius_shiftedSite_ge,
    `BRW.Simplified.routedCrossing_present,
    `BRW.Simplified.displacedStep_divergence,
    `BRW.Simplified.displacedSpineFlow_unit,
    `BRW.Simplified.displacedSpineFlow_zero_of_missing,
    `BRW.Merged.Route.cross,
    `BRW.Merged.Route.Block,
    `BRW.Merged.Route.Block.append,
    `BRW.Merged.Route.Block.reverse,
    `BRW.Merged.Route.increasing,
    `BRW.Merged.Route.one_axis,
    `BRW.Merged.Route.partial_walk,
    `BRW.Merged.Route.walk,
    `BRW.Merged.Route.replacement,
    `BRW.Merged.Route.replacement_bound,
    `BRW.Merged.Route.every_step,
    `BRW.Merged.Route.Blocks.time_tendsto,
    `BRW.Merged.Route.Blocks.consistent,
    `BRW.Merged.Route.Blocks.path_eq,
    `BRW.Merged.Route.Blocks.arrival,
    `BRW.Merged.Route.Blocks.takes_step,
    `BRW.Merged.Route.Blocks.goes_to_infinity,
    `BRW.Merged.Route.Blocks.segment_cross,
    `BRW.Merged.Route.Blocks.total_cross,
    `BRW.Merged.Route.Realizes,
    `BRW.Merged.Route.infinite_path,
    `BRW.Simplified.shiftedSite_of_height_le_four,
    `BRW.Simplified.routedCrossing_single_step,
    `BRW.Simplified.routedCrossing_between]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Route.next_between,
    `BRW.Merged.Route.two_ends,
    `BRW.Merged.Route.nonzero_height,
    `BRW.Merged.Route.all_inside,
    `BRW.Merged.Route.positive_eq,
    `BRW.Merged.Route.once,
    `BRW.Merged.Route.actual_once,
    `BRW.Merged.height_comparable,
    `BRW.Merged.Route.radial_cap,
    `BRW.Merged.Route.scale_box,
    `BRW.Simplified.routedCrossing_near,
    `BRW.Simplified.routed_scales,
    `BRW.Simplified.shiftedSite_atom_le,
    `BRW.Simplified.routeUse_le_scale,
    `BRW.Simplified.routeUse_column,
    `BRW.Simplified.displacedStep_origin_bound,
    `BRW.Simplified.spineBoxVisits_mean,
    `BRW.Simplified.integrable_sampledCrossings,
    `BRW.Simplified.conditionalSpineFlow_unit,
    `BRW.Simplified.condExp_sharedCoordinate,
    `BRW.Simplified.shiftAverage_eq_sum,
    `BRW.Simplified.displacedCurrent_eq_fibres,
    `BRW.Simplified.forestLaw,
    `BRW.Simplified.forest_avoid_le,
    `BRW.Simplified.forest_round,
    `BRW.Simplified.Exploration.batchSize_mass,
    `BRW.Simplified.Exploration.frontier_preserving,
    `BRW.Simplified.Exploration.frontier_restart,
    `BRW.Simplified.Exploration.runRound_norm_le,
    `BRW.Simplified.forest_round_restart_le_half,
    `BRW.Simplified.Exploration.stopped_round,
    `BRW.Simplified.forest_rounds_tail]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.selectedBushes_preserving,
    `BRW.Simplified.sidePrefix_probability,
    `BRW.Simplified.allSideBushes_probability,
    `BRW.Simplified.spine_missing_tail,
    `BRW.Simplified.box_square_le_of_parts,
    `BRW.Simplified.shellShiftScale_bounds,
    `BRW.Simplified.cube_spine_green_bound,
    `BRW.Simplified.shiftAverage_visit_le,
    `BRW.Simplified.conditional_square_on,
    `BRW.Simplified.sum_shell_cube_visits,
    `BRW.Simplified.shell_visits_square_bound,
    `BRW.Simplified.largeShellEnergy_scale,
    `BRW.Merged.Route.discrete,
    `BRW.Merged.Route.nearest,
    `BRW.Simplified.smallSite_missing,
    `BRW.Merged.choice_bound,
    `BRW.Merged.every_scale,
    `BRW.Simplified.shellHole_union,
    `BRW.Simplified.shellHole_probability,
    `BRW.Simplified.smallSite_occupation,
    `BRW.Merged.Route.beyond_third,
    `BRW.Simplified.mean_input_outside,
    `BRW.Simplified.routeUse_finite_row,
    `BRW.Simplified.smallShell_good_energy,
    `BRW.Simplified.shell_crossing_fourth,
    `BRW.Simplified.shell_energy_on_event,
    `BRW.Simplified.conditionalSpineFlow_core_energy,
    `BRW.Merged.ceiling_comparable,
    `BRW.Merged.sublinear_radius,
    `BRW.Merged.balance_powers,
    `BRW.Merged.balanced_exponent,
    `BRW.Merged.balanced_bound]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.mean_energy_of_shell,
    `BRW.Merged.finite_mean_energy,
    `BRW.Merged.resistance_comparison,
    `BRW.Merged.transience,
    `BRW.Merged.OnTrace.bonds,
    `BRW.Merged.OnTrace.factorization,
    `BRW.Merged.OnTrace.supported_ae,
    `BRW.Merged.OnTrace.divergence_ae,
    `BRW.Merged.OnTrace.contraction,
    `BRW.Merged.OnTrace.valid_ae,
    `BRW.Simplified.Dimer.base_eq_iff,
    `BRW.Simplified.Dimer.mem_sites_base,
    `BRW.Simplified.Dimer.Colony,
    `BRW.Simplified.Dimer.finite_dimer_fibres,
    `BRW.Simplified.Dimer.locallyFinite_ae,
    `BRW.Merged.Contracted.Link.bridge,
    `BRW.Merged.Contracted.is_tree,
    `BRW.Merged.Contracted.unique_ray,
    `BRW.Simplified.Dimer.bonds_card_le_two,
    `BRW.Simplified.Dimer.joiningBonds,
    `BRW.Merged.GammaEdge,
    `BRW.Merged.finite_gamma_inc,
    `BRW.Merged.Contracted.Link.gamma,
    `BRW.Merged.Contracted.Link.gamma_ends,
    `BRW.Merged.Contracted.Link.gamma_bond,
    `BRW.Merged.Contracted.Link.gamma_injective,
    `BRW.Merged.gamma_contains,
    `BRW.Merged.gamma_connected,
    `BRW.Merged.gamma_network,
    `BRW.Merged.representative,
    `BRW.Merged.project_root,
    `BRW.Merged.project_base]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.project_finite,
    `BRW.Merged.copyBond,
    `BRW.Simplified.Dimer.formalRootPort,
    `BRW.Simplified.Dimer.exits,
    `BRW.Simplified.Dimer.Fits,
    `BRW.Simplified.Dimer.labelCount_le_factorial,
    `BRW.Simplified.Dimer.singleton_weight_lower,
    `BRW.Simplified.Dimer.entranceIndependent,
    `BRW.Merged.Ports.no_geometric_weight,
    `BRW.Simplified.Dimer.insertion_card,
    `BRW.Simplified.Dimer.insertion_sites,
    `BRW.Simplified.Dimer.insertion_exits,
    `BRW.Simplified.Dimer.insertionFactor,
    `BRW.Simplified.Dimer.insertion_mass,
    `BRW.Simplified.Dimer.insertion_subtree_law,
    `BRW.Merged.Ports.fixed,
    `BRW.Merged.Ports.constant,
    `BRW.Merged.Ports.deletion,
    `BRW.Merged.Ports.weight_pos,
    `BRW.Merged.Ports.constant_pos,
    `BRW.Merged.Ports.half,
    `BRW.Simplified.Dimer.portCoefficient_spec,
    `BRW.Simplified.Dimer.colony_names_law,
    `BRW.Simplified.Dimer.tableMarkMeasure_atom,
    `BRW.Simplified.Dimer.actual_mark_cylinder,
    `BRW.Simplified.Dimer.weight_relabel,
    `BRW.Simplified.Dimer.portCoefficient_relabel,
    `BRW.Simplified.Dimer.mark_product_relabel,
    `BRW.Simplified.Dimer.publicProbes_separate,
    `BRW.Merged.obs_measurable,
    `BRW.Merged.posterior_same,
    `BRW.Merged.Contracted.Link.component]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Contracted.named_component,
    `BRW.Merged.free_uncrossed,
    `BRW.Merged.Ports.eligible,
    `BRW.Merged.Ports.assigned,
    `BRW.Merged.Ports.colony_fibre,
    `BRW.Simplified.Dimer.BranchShape.ordered_assignment_unique,
    `BRW.Simplified.Dimer.named_simplex_mass,
    `BRW.Simplified.Dimer.RankedChart.address_probability,
    `BRW.Simplified.Dimer.BranchShape.node_products,
    `BRW.Simplified.Dimer.BranchShape.endpoint_assignment_density,
    `BRW.Simplified.Dimer.named_endpoint_density,
    `BRW.Simplified.Dimer.NamedTreeInventory.chart_injective,
    `BRW.Simplified.Dimer.ordinary_forest_product,
    `BRW.Simplified.Dimer.named_forest_density,
    `BRW.Simplified.Dimer.marked_forest_probability,
    `BRW.Simplified.Dimer.ForestDiagram.probability,
    `BRW.Simplified.Dimer.treeRejoinEquiv,
    `BRW.Simplified.Dimer.TreeRejoin.on_path,
    `BRW.Simplified.Dimer.NamedForestInventory.rejoin_observation,
    `BRW.Simplified.Dimer.NamedForestInventory.rejoin_publicCut,
    `BRW.Simplified.Dimer.NamedForestInventory.pairing_density,
    `BRW.Simplified.Dimer.NamedForestInventory.physical_exchange,
    `BRW.Simplified.Dimer.NamedForestInventory.public_exchange,
    `BRW.Simplified.Dimer.NamedForestInventory.rejoin_integral,
    `BRW.Simplified.Dimer.original_marked_pairing,
    `BRW.Simplified.Dimer.ray_gate_count,
    `BRW.Simplified.Dimer.rayRootKeys_box,
    `BRW.Simplified.Dimer.window_root_names_eq,
    `BRW.Simplified.Dimer.window_boundary_eq,
    `BRW.Simplified.Dimer.marked_boundary_integrals,
    `BRW.Simplified.Dimer.publicCutMeasure_ext,
    `BRW.Simplified.Dimer.bounded_public_exchange]
  BRW.Merged.Verifier.locate usage [
    `BRW.Simplified.Dimer.exhaust_ray_integral,
    `BRW.Merged.Sides.distinguish,
    `BRW.Merged.Sides.measurable_score,
    `BRW.Merged.Sides.exchange_ae,
    `BRW.Merged.Sides.realize,
    `BRW.Merged.Sides.atom,
    `BRW.Merged.Sides.conditional,
    `BRW.Merged.Sides.single,
    `BRW.Merged.Good.candidates,
    `BRW.Merged.Good.find_side,
    `BRW.Merged.Good.recover_time,
    `BRW.Merged.Regular.alpha_eq,
    `BRW.Merged.Regular.positive_side,
    `BRW.Merged.Network.graphBall,
    `BRW.Merged.Network.connected_subset_ball,
    `BRW.Merged.Good.side_connected,
    `BRW.Merged.Good.side_in_ball,
    `BRW.Merged.namedBoundary_eq,
    `BRW.Merged.namedBoundary_card,
    `BRW.Merged.gamma_kappa,
    `BRW.Merged.cutCurrent_eq,
    `BRW.Merged.Regular.mean_eq,
    `BRW.Merged.Uncrossed,
    `BRW.Merged.no_change_unretained,
    `BRW.Merged.selected_flux_le,
    `BRW.Merged.Regular.flux_eq,
    `BRW.Merged.Regular.flux_le,
    `BRW.Merged.Good.reindex,
    `BRW.Merged.Good.retained_real,
    `BRW.Merged.Regular.cost_integral,
    `BRW.Merged.cost_mono,
    `BRW.Merged.exhaust_cost]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Regular.no_flow,
    `BRW.Merged.contactPairs,
    `BRW.Merged.contact_count_eq,
    `BRW.Merged.contact_pos,
    `BRW.Merged.contacts_finite_ae,
    `BRW.Merged.within_dimer,
    `BRW.Merged.distance_three,
    `BRW.Merged.Contact.below,
    `BRW.Merged.Contact.changed_subset,
    `BRW.Merged.Contact.cutoff,
    `BRW.athreyaNeyHeightTail_proved,
    `BRW.Merged.Bushes.paired,
    `BRW.Merged.Bushes.data_law,
    `BRW.Merged.Bushes.data_marginal,
    `BRW.Merged.Bushes.data_independent,
    `BRW.Merged.Bushes.present_iff,
    `BRW.Merged.Bushes.independent,
    `BRW.Merged.Scale.population_mean,
    `BRW.Merged.Scale.generation_zero,
    `BRW.Merged.Scale.generation_pos,
    `BRW.Merged.Contact.below_eq,
    `BRW.Merged.Contact.below_mean,
    `BRW.Merged.Contact.group_by_sum,
    `BRW.Merged.Contact.reciprocal_cubic,
    `BRW.Merged.Contact.sum_far,
    `BRW.Merged.Contact.sum_heights,
    `BRW.Merged.Contact.finite_sum,
    `BRW.Merged.Contact.sum_linear,
    `BRW.Merged.Contact.below_linear,
    `BRW.Merged.Contact.total_mean,
    `BRW.Merged.Contact.total_markov,
    `BRW.Merged.Contact.block_tail]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.Contact.ceil_control,
    `BRW.Merged.pattern,
    `BRW.Merged.pattern_external,
    `BRW.Merged.pattern_owner,
    `BRW.Merged.pattern_singleton,
    `BRW.Merged.pattern_table_card,
    `BRW.Merged.pattern_probability,
    `BRW.Merged.trial_words_injective,
    `BRW.Merged.Uniform.width,
    `BRW.Merged.Uniform.unique,
    `BRW.Merged.Uniform.draw,
    `BRW.Merged.Uniform.empty_first,
    `BRW.Merged.Uniform.law,
    `BRW.Merged.Uniform.joint,
    `BRW.Merged.Uniform.at_entrance,
    `BRW.Merged.Uniform.output_preserving,
    `BRW.Merged.Uniform.empty,
    `BRW.Merged.Uniform.event,
    `BRW.Merged.Uniform.event_free,
    `BRW.Merged.Uniform.finite_trials,
    `BRW.Merged.Uniform.independent,
    `BRW.Merged.Uniform.trials,
    `BRW.Merged.Uniform.free,
    `BRW.Merged.Uniform.frequency,
    `BRW.Merged.emptyMass_lower,
    `BRW.Merged.pattern_mass_lower,
    `BRW.Merged.threshold_mass,
    `BRW.Merged.conditional_trials,
    `BRW.Merged.successful_free,
    `BRW.Merged.success_probability,
    `BRW.Merged.success_independent,
    `BRW.Merged.positive_density]
  BRW.Merged.Verifier.locate usage [
    `BRW.Merged.trials,
    `BRW.Merged.Uniform.counted_le,
    `BRW.Merged.Uniform.block_lower,
    `BRW.Merged.block_cs,
    `BRW.Merged.Uniform.grows,
    `BRW.Merged.Uniform.contact_growth,
    `BRW.Merged.Uniform.convergence_growth,
    `BRW.Merged.Uniform.eventually_large,
    `BRW.Merged.Uniform.growth_fatou,
    `BRW.Merged.Uniform.convergence_block_tail,
    `BRW.Merged.costs_diverge,
    `BRW.Merged.successful_edge,
    `BRW.Merged.gamma_recurrent,
    `BRW.Merged.recurrence]
  BRW.Merged.Verifier.checkEnvironment usage
