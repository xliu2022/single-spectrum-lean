module

meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import all SingleSpectrum
import all SingleSpectrum.Analysis.BWeightBounds
import all SingleSpectrum.Analysis.ColorThreshold
import all SingleSpectrum.Analysis.CrossingDensity
import all SingleSpectrum.Analysis.DiscreteTracking
import all SingleSpectrum.Analysis.FiniteBox
import all SingleSpectrum.Analysis.FiniteCollision
import all SingleSpectrum.Analysis.FiniteGram
import all SingleSpectrum.Analysis.FivePart
import all SingleSpectrum.Analysis.FivePartRange
import all SingleSpectrum.Analysis.FivePartReduction
import all SingleSpectrum.Analysis.FixedPoint
import all SingleSpectrum.Analysis.GapFilling
import all SingleSpectrum.Analysis.IntervalFromSequence
import all SingleSpectrum.Analysis.Iteration
import all SingleSpectrum.Analysis.PaperAnalysis
import all SingleSpectrum.Analysis.PolynomialBounds
import all SingleSpectrum.Analysis.Sequence
import all SingleSpectrum.Analysis.Simplex
import all SingleSpectrum.Analysis.SparseConeBounds
import all SingleSpectrum.Analysis.StoppedTracking
import all SingleSpectrum.Analysis.SymmetricSums
import all SingleSpectrum.Analysis.SymmetricTupleWeights
import all SingleSpectrum.Analysis.TransferClosure
import all SingleSpectrum.Analysis.TransferRange
import all SingleSpectrum.Analysis.TriangleDriftBounds
import all SingleSpectrum.Analysis.TriangleProcessParameters
import all SingleSpectrum.Analysis.UniformityTransfer
import all SingleSpectrum.Certificate.C5.Bits
import all SingleSpectrum.Certificate.C5.Block0
import all SingleSpectrum.Certificate.C5.Block0Data
import all SingleSpectrum.Certificate.C5.Block1
import all SingleSpectrum.Certificate.C5.Block1Data
import all SingleSpectrum.Certificate.C5.Block2
import all SingleSpectrum.Certificate.C5.Block2Data
import all SingleSpectrum.Certificate.C5.Block3
import all SingleSpectrum.Certificate.C5.Block3Data
import all SingleSpectrum.Certificate.C5.Block4
import all SingleSpectrum.Certificate.C5.Block4Data
import all SingleSpectrum.Certificate.C5.Block5
import all SingleSpectrum.Certificate.C5.Block5Data
import all SingleSpectrum.Certificate.C5.Block6
import all SingleSpectrum.Certificate.C5.Block6Data
import all SingleSpectrum.Certificate.C5.BoundCheck0
import all SingleSpectrum.Certificate.C5.BoundCheck1
import all SingleSpectrum.Certificate.C5.BoundCheck10
import all SingleSpectrum.Certificate.C5.BoundCheck11
import all SingleSpectrum.Certificate.C5.BoundCheck12
import all SingleSpectrum.Certificate.C5.BoundCheck13
import all SingleSpectrum.Certificate.C5.BoundCheck14
import all SingleSpectrum.Certificate.C5.BoundCheck15
import all SingleSpectrum.Certificate.C5.BoundCheck16
import all SingleSpectrum.Certificate.C5.BoundCheck17
import all SingleSpectrum.Certificate.C5.BoundCheck18
import all SingleSpectrum.Certificate.C5.BoundCheck19
import all SingleSpectrum.Certificate.C5.BoundCheck2
import all SingleSpectrum.Certificate.C5.BoundCheck20
import all SingleSpectrum.Certificate.C5.BoundCheck21
import all SingleSpectrum.Certificate.C5.BoundCheck22
import all SingleSpectrum.Certificate.C5.BoundCheck23
import all SingleSpectrum.Certificate.C5.BoundCheck24
import all SingleSpectrum.Certificate.C5.BoundCheck25
import all SingleSpectrum.Certificate.C5.BoundCheck26
import all SingleSpectrum.Certificate.C5.BoundCheck3
import all SingleSpectrum.Certificate.C5.BoundCheck4
import all SingleSpectrum.Certificate.C5.BoundCheck5
import all SingleSpectrum.Certificate.C5.BoundCheck6
import all SingleSpectrum.Certificate.C5.BoundCheck7
import all SingleSpectrum.Certificate.C5.BoundCheck8
import all SingleSpectrum.Certificate.C5.BoundCheck9
import all SingleSpectrum.Certificate.C5.BoundLast
import all SingleSpectrum.Certificate.C5.CertifiedDensity
import all SingleSpectrum.Certificate.C5.Coverage
import all SingleSpectrum.Certificate.C5.CycleWitnesses
import all SingleSpectrum.Certificate.C5.DensityFromCertificate
import all SingleSpectrum.Certificate.C5.Encoding
import all SingleSpectrum.Certificate.C5.ExtensionCheck0
import all SingleSpectrum.Certificate.C5.ExtensionCheck1
import all SingleSpectrum.Certificate.C5.ExtensionCheck10
import all SingleSpectrum.Certificate.C5.ExtensionCheck11
import all SingleSpectrum.Certificate.C5.ExtensionCheck12
import all SingleSpectrum.Certificate.C5.ExtensionCheck13
import all SingleSpectrum.Certificate.C5.ExtensionCheck14
import all SingleSpectrum.Certificate.C5.ExtensionCheck15
import all SingleSpectrum.Certificate.C5.ExtensionCheck16
import all SingleSpectrum.Certificate.C5.ExtensionCheck17
import all SingleSpectrum.Certificate.C5.ExtensionCheck18
import all SingleSpectrum.Certificate.C5.ExtensionCheck19
import all SingleSpectrum.Certificate.C5.ExtensionCheck2
import all SingleSpectrum.Certificate.C5.ExtensionCheck20
import all SingleSpectrum.Certificate.C5.ExtensionCheck21
import all SingleSpectrum.Certificate.C5.ExtensionCheck22
import all SingleSpectrum.Certificate.C5.ExtensionCheck23
import all SingleSpectrum.Certificate.C5.ExtensionCheck24
import all SingleSpectrum.Certificate.C5.ExtensionCheck25
import all SingleSpectrum.Certificate.C5.ExtensionCheck26
import all SingleSpectrum.Certificate.C5.ExtensionCheck27
import all SingleSpectrum.Certificate.C5.ExtensionCheck28
import all SingleSpectrum.Certificate.C5.ExtensionCheck29
import all SingleSpectrum.Certificate.C5.ExtensionCheck3
import all SingleSpectrum.Certificate.C5.ExtensionCheck30
import all SingleSpectrum.Certificate.C5.ExtensionCheck31
import all SingleSpectrum.Certificate.C5.ExtensionCheck32
import all SingleSpectrum.Certificate.C5.ExtensionCheck33
import all SingleSpectrum.Certificate.C5.ExtensionCheck4
import all SingleSpectrum.Certificate.C5.ExtensionCheck5
import all SingleSpectrum.Certificate.C5.ExtensionCheck6
import all SingleSpectrum.Certificate.C5.ExtensionCheck7
import all SingleSpectrum.Certificate.C5.ExtensionCheck8
import all SingleSpectrum.Certificate.C5.ExtensionCheck9
import all SingleSpectrum.Certificate.C5.ExtensionChecks
import all SingleSpectrum.Certificate.C5.FastKernels
import all SingleSpectrum.Certificate.C5.FastScore
import all SingleSpectrum.Certificate.C5.FastSelectBits
import all SingleSpectrum.Certificate.C5.FiniteChecks
import all SingleSpectrum.Certificate.C5.FiniteChunking
import all SingleSpectrum.Certificate.C5.GramData
import all SingleSpectrum.Certificate.C5.GroupedScore
import all SingleSpectrum.Certificate.C5.IntegerTables
import all SingleSpectrum.Certificate.C5.PermutationEdgeMapData
import all SingleSpectrum.Certificate.C5.PermutationEdgeMaps
import all SingleSpectrum.Certificate.C5.PermutationEnumToLexData
import all SingleSpectrum.Certificate.C5.Permutations
import all SingleSpectrum.Certificate.C5.RawBits
import all SingleSpectrum.Certificate.C5.RawEncoding
import all SingleSpectrum.Certificate.C5.RawScore
import all SingleSpectrum.Certificate.C5.RawTables
import all SingleSpectrum.Certificate.C5.ReductionAction
import all SingleSpectrum.Certificate.C5.ReductionActionData
import all SingleSpectrum.Certificate.C5.ReductionData0
import all SingleSpectrum.Certificate.C5.ReductionData1
import all SingleSpectrum.Certificate.C5.ReductionData10
import all SingleSpectrum.Certificate.C5.ReductionData11
import all SingleSpectrum.Certificate.C5.ReductionData12
import all SingleSpectrum.Certificate.C5.ReductionData13
import all SingleSpectrum.Certificate.C5.ReductionData14
import all SingleSpectrum.Certificate.C5.ReductionData15
import all SingleSpectrum.Certificate.C5.ReductionData16
import all SingleSpectrum.Certificate.C5.ReductionData17
import all SingleSpectrum.Certificate.C5.ReductionData18
import all SingleSpectrum.Certificate.C5.ReductionData19
import all SingleSpectrum.Certificate.C5.ReductionData2
import all SingleSpectrum.Certificate.C5.ReductionData20
import all SingleSpectrum.Certificate.C5.ReductionData21
import all SingleSpectrum.Certificate.C5.ReductionData22
import all SingleSpectrum.Certificate.C5.ReductionData23
import all SingleSpectrum.Certificate.C5.ReductionData24
import all SingleSpectrum.Certificate.C5.ReductionData25
import all SingleSpectrum.Certificate.C5.ReductionData26
import all SingleSpectrum.Certificate.C5.ReductionData27
import all SingleSpectrum.Certificate.C5.ReductionData28
import all SingleSpectrum.Certificate.C5.ReductionData29
import all SingleSpectrum.Certificate.C5.ReductionData3
import all SingleSpectrum.Certificate.C5.ReductionData30
import all SingleSpectrum.Certificate.C5.ReductionData31
import all SingleSpectrum.Certificate.C5.ReductionData32
import all SingleSpectrum.Certificate.C5.ReductionData33
import all SingleSpectrum.Certificate.C5.ReductionData4
import all SingleSpectrum.Certificate.C5.ReductionData5
import all SingleSpectrum.Certificate.C5.ReductionData6
import all SingleSpectrum.Certificate.C5.ReductionData7
import all SingleSpectrum.Certificate.C5.ReductionData8
import all SingleSpectrum.Certificate.C5.ReductionData9
import all SingleSpectrum.Certificate.C5.RepresentativeBounds
import all SingleSpectrum.Certificate.C5.Representatives
import all SingleSpectrum.Certificate.C5.RootAction
import all SingleSpectrum.Certificate.C5.RootCheck
import all SingleSpectrum.Certificate.C5.Score
import all SingleSpectrum.Certificate.C5.ScoreExpectation
import all SingleSpectrum.Certificate.C5.TwoRootGrouping
import all SingleSpectrum.Certificate.C5.TwoRootGroupingData
import all SingleSpectrum.Certificate.C5.TwoRootKernel
import all SingleSpectrum.Combinatorics.BLabelWitness
import all SingleSpectrum.Combinatorics.BNeighborhoods
import all SingleSpectrum.Combinatorics.CliqueProduct
import all SingleSpectrum.Combinatorics.ColoringExtension
import all SingleSpectrum.Combinatorics.ColumnReduction
import all SingleSpectrum.Combinatorics.ComponentColoring
import all SingleSpectrum.Combinatorics.ComponentLagrangian
import all SingleSpectrum.Combinatorics.ConeApex
import all SingleSpectrum.Combinatorics.ConeClosure
import all SingleSpectrum.Combinatorics.ConeRecovery
import all SingleSpectrum.Combinatorics.ConeRestore
import all SingleSpectrum.Combinatorics.CycleColoring
import all SingleSpectrum.Combinatorics.Deletion
import all SingleSpectrum.Combinatorics.EdgeMatching
import all SingleSpectrum.Combinatorics.GeneralColoringExtension
import all SingleSpectrum.Combinatorics.IteratedComponentColoring
import all SingleSpectrum.Combinatorics.MultiProductColoring
import all SingleSpectrum.Combinatorics.ProductColoring
import all SingleSpectrum.Combinatorics.RecoveryCounting
import all SingleSpectrum.Combinatorics.RecoveryLocal
import all SingleSpectrum.Combinatorics.RecoveryPattern
import all SingleSpectrum.Combinatorics.Rectangle
import all SingleSpectrum.Combinatorics.SuspensionAnchors
import all SingleSpectrum.Combinatorics.SuspensionRemoval
import all SingleSpectrum.Combinatorics.TwoRoots
import all SingleSpectrum.CommonTactics
import all SingleSpectrum.Construction.LocalRepair
import all SingleSpectrum.Construction.Main
import all SingleSpectrum.Construction.MediumSparsity
import all SingleSpectrum.Construction.PartialSpread
import all SingleSpectrum.Construction.PartialSpreadExistence
import all SingleSpectrum.Construction.PartialSpreadFromSelection
import all SingleSpectrum.Construction.PartialSpreadRepair
import all SingleSpectrum.Construction.SparseFromSpread
import all SingleSpectrum.Construction.SparsePadding
import all SingleSpectrum.Construction.SparseSequence
import all SingleSpectrum.Construction.SpreadRepair
import all SingleSpectrum.Construction.SpreadSTS
import all SingleSpectrum.Construction.SpreadTriple
import all SingleSpectrum.Construction.SpreadTripleRepair
import all SingleSpectrum.Construction.SpreadUnion
import all SingleSpectrum.Construction.ThreeUniform
import all SingleSpectrum.Construction.TriangleHistory
import all SingleSpectrum.Construction.TriangleHistoryConcentration
import all SingleSpectrum.Construction.TriangleHistorySpread
import all SingleSpectrum.Construction.TriangleHistorySuccess
import all SingleSpectrum.Construction.TriangleKernel
import all SingleSpectrum.Construction.TriangleKernelBounds
import all SingleSpectrum.Construction.TriangleKernelDrift
import all SingleSpectrum.Hypergraph.Basic
import all SingleSpectrum.Hypergraph.Blowup
import all SingleSpectrum.Hypergraph.Cone
import all SingleSpectrum.Hypergraph.CycleComponents
import all SingleSpectrum.Hypergraph.DenseProduct
import all SingleSpectrum.Hypergraph.GeneralProductShadow
import all SingleSpectrum.Hypergraph.Isolates
import all SingleSpectrum.Hypergraph.LegalColoring
import all SingleSpectrum.Hypergraph.Product
import all SingleSpectrum.Hypergraph.ProductAssociativity
import all SingleSpectrum.Hypergraph.ProductMaps
import all SingleSpectrum.Hypergraph.Reinforced
import all SingleSpectrum.Hypergraph.RestrictionMaps
import all SingleSpectrum.Hypergraph.Shadow
import all SingleSpectrum.Hypergraph.SmallConfigurations
import all SingleSpectrum.Hypergraph.SparseIsolates
import all SingleSpectrum.Hypergraph.SparseRelabel
import all SingleSpectrum.Hypergraph.Sparsity
import all SingleSpectrum.Hypergraph.Steiner
import all SingleSpectrum.Hypergraph.SteinerCounting
import all SingleSpectrum.Hypergraph.Substitution
import all SingleSpectrum.Hypergraph.Suspension
import all SingleSpectrum.Hypergraph.TemplateSubstitution
import all SingleSpectrum.Hypergraph.TrianglePacking
import all SingleSpectrum.Hypergraph.TriangleRemoval
import all SingleSpectrum.Hypergraph.TriangleRemovalCounting
import all SingleSpectrum.Hypergraph.UniformShadow
import all SingleSpectrum.Lagrangian.BFree
import all SingleSpectrum.Lagrangian.BLinkBounds
import all SingleSpectrum.Lagrangian.BPartition
import all SingleSpectrum.Lagrangian.BWitnessBounds
import all SingleSpectrum.Lagrangian.Basic
import all SingleSpectrum.Lagrangian.Codegree
import all SingleSpectrum.Lagrangian.Cone
import all SingleSpectrum.Lagrangian.ConeIsolates
import all SingleSpectrum.Lagrangian.ConeWeights
import all SingleSpectrum.Lagrangian.DenseProduct
import all SingleSpectrum.Lagrangian.FlagSampling
import all SingleSpectrum.Lagrangian.JFree
import all SingleSpectrum.Lagrangian.LegalColorCount
import all SingleSpectrum.Lagrangian.Reinforced
import all SingleSpectrum.Lagrangian.Restriction
import all SingleSpectrum.Lagrangian.Sampling
import all SingleSpectrum.Lagrangian.SingleRoot
import all SingleSpectrum.Lagrangian.Sparse
import all SingleSpectrum.Lagrangian.SparseCone
import all SingleSpectrum.Lagrangian.SparseConeDefect
import all SingleSpectrum.Lagrangian.StarBound
import all SingleSpectrum.Lagrangian.Stationarity
import all SingleSpectrum.Lagrangian.Substitution
import all SingleSpectrum.Lagrangian.Support
import all SingleSpectrum.Lagrangian.Suspension
import all SingleSpectrum.Lagrangian.TemplateSubstitution
import all SingleSpectrum.Lagrangian.UniformShadow
import all SingleSpectrum.Lagrangian.WeightedMantel
import all SingleSpectrum.Probability.FiniteChain
import all SingleSpectrum.Probability.FiniteHistory
import all SingleSpectrum.Probability.FiniteHistoryConcentration
import all SingleSpectrum.Probability.FiniteHistorySupport
import all SingleSpectrum.Probability.FiniteHistoryTracking
import all SingleSpectrum.Probability.FiniteLaw
import all SingleSpectrum.Probability.FinitePreservation
import all SingleSpectrum.Probability.FiniteSampling
import all SingleSpectrum.Probability.RareIncrement
import all SingleSpectrum.Probability.RareIncrementSupport
import all SingleSpectrum.Probability.SequentialSpread
import all SingleSpectrum.Targets
import all SingleSpectrum.Turan.AsymptoticNormalization
import all SingleSpectrum.Turan.BFree
import all SingleSpectrum.Turan.Basic
import all SingleSpectrum.Turan.Classes
import all SingleSpectrum.Turan.ConeClass
import all SingleSpectrum.Turan.DensityBridge
import all SingleSpectrum.Turan.FivePartClass
import all SingleSpectrum.Turan.FivePartClosure
import all SingleSpectrum.Turan.FivePartProduct
import all SingleSpectrum.Turan.FivePartSupremum
import all SingleSpectrum.Turan.FlagCertificate
import all SingleSpectrum.Turan.HomAvoidingApproximation
import all SingleSpectrum.Turan.HomDensity
import all SingleSpectrum.Turan.HomSampling
import all SingleSpectrum.Turan.JFree
import all SingleSpectrum.Turan.LagrangianLowerBound
import all SingleSpectrum.Turan.ProductCriterion
import all SingleSpectrum.Turan.ReinforcedClass
import all SingleSpectrum.Turan.ReinforcedColumnReduction
import all SingleSpectrum.Turan.ReinforcedProduct
import all SingleSpectrum.Turan.ReinforcedSupremum
import all SingleSpectrum.Turan.Spectrum
import all SingleSpectrum.Turan.SuspensionClass
import all SingleSpectrum.Turan.UniformityTransfer
import all Solution

/-! Audit every declaration owned by a project module, not just its namespace.

Each proof module has a direct `import all` generated by the verification
driver. This loads private declarations and the bodies used to check them.
The private environment view and module ownership include generated
auxiliaries whose names are outside `SingleSpectrum`, including the auxiliary
lemmas produced by kernel-checked finite decisions.
`collectAxioms` follows types and values transitively, so unused declarations
and their dependencies are audited as well as the final theorem.

Failure is an elaboration error and therefore a nonzero Lean exit status.
The three permitted axioms are the ordinary logical axioms of Lean/mathlib.
-/

open Lean Elab Command in
run_cmd do
  let progress (message : String) : IO Unit := do
    let stream ← IO.getStdout
    stream.putStrLn message
    stream.flush
  progress "SINGLE_SPECTRUM_AXIOM_AUDIT_START: imports are ready"
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let isProjectModule := fun (name : Name) =>
    name == `Solution || (`SingleSpectrum).isPrefixOf name
  let projectModuleCount := (moduleNames.filter isProjectModule).size
  unless projectModuleCount > 0 do
    throwError "No project modules were imported for the axiom audit"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut theoremCount := 0
  let mut privateCount := 0
  let declarations := env.constants.toList
  progress s!"SINGLE_SPECTRUM_AXIOM_AUDIT_POPULATION: {declarations.length} environment declarations, {projectModuleCount} project modules"
  for (name, info) in declarations do
    let owner? := (env.getModuleIdxFor? name).bind fun index => moduleNames[index.toNat]?
    let ownedByProject := owner?.any isProjectModule
    if ownedByProject then
      if info.isAxiom then
        throwError "Project axiom in {owner?}: {name}"
      count := count + 1
      if info matches .thmInfo _ then
        theoremCount := theoremCount + 1
      if name.toString.startsWith "_private." then
        privateCount := privateCount + 1
      let axioms ← Lean.collectAxioms name
      let unexpected := axioms.filter fun a => !allowed.contains a
      if !unexpected.isEmpty then
        throwError "Unapproved axioms for {name} (module {owner?}): {unexpected.toList}"
      if count % 1000 == 0 then
        progress s!"SINGLE_SPECTRUM_AXIOM_AUDIT_PROGRESS: {count} project declarations checked"
    else if (name.toString.startsWith "SingleSpectrum." ||
        name.toString.startsWith "_private.SingleSpectrum.") && owner?.isNone then
      throwError "Project-named declaration has no auditable imported-module owner: {name}"
  unless count > 0 && theoremCount > 0 && privateCount > 0 do
    throwError "Incomplete audit population: {count} declarations, {theoremCount} theorems, {privateCount} private declarations"
  logInfo m!"SINGLE_SPECTRUM_AXIOM_AUDIT_PASS: {count} declarations, {theoremCount} theorems, {privateCount} private declarations, {projectModuleCount} project modules; only propext, Classical.choice, Quot.sound."

#print axioms SingleSpectrum.three_uniform_interval_of_cubic_sequence_and_fivePart
#print axioms SingleSpectrum.closed_set_interval_of_fivePart
#print axioms SingleSpectrum.fivePartMap_eq_reducedFivePart
#print axioms SingleSpectrum.cliqueProduct_card_eq_iff
#print axioms SingleSpectrum.legal_tightCyclePower_is_projection
#print axioms SingleSpectrum.RGraph.tendsto_turanDensity
#print axioms SingleSpectrum.RGraph.lagrangian_le_turanDensity_of_noHom
#print axioms SingleSpectrum.RGraph.turanDensity_eq_homAvoidingLagrangianSup
#print axioms SingleSpectrum.RGraph.Hom.turanDensity_le
#print axioms SingleSpectrum.RGraph.turanDensity_blowUp
#print axioms SingleSpectrum.densityLagrangianBridge
#print axioms SingleSpectrum.fourEdgeB_turanDensity_le
#print axioms SingleSpectrum.RGraph.IsOptimal.factorial_mul_vertexCoefficient
#print axioms SingleSpectrum.RGraph.Sparse.cone_lagrangian_le_four_ninths
#print axioms SingleSpectrum.RGraph.cone_optimal_base_weight_le_of_subgraph
#print axioms SingleSpectrum.RGraph.sSup_cone_addIsolates_lagrangian
#print axioms SingleSpectrum.RGraph.majorityRecoveryHom
#print axioms SingleSpectrum.closedSingleTuranSpectrum_closedUnderFivePart
#print axioms SingleSpectrum.RGraph.lagrangian_suspension_explicit
#print axioms SingleSpectrum.strictMonoOn_transferMap
#print axioms SingleSpectrum.paper_main_of_three_uniform_and_transfers
#print axioms SingleSpectrum.C5Certificate.expected_codeScore_nonneg
#print axioms SingleSpectrum.C5Certificate.finite_six_vertex_bound
#print axioms SingleSpectrum.tightFiveCycle_turanDensity_le
#print axioms SingleSpectrum.tightFiveCycle_turanDensity_lt_twelve_twentyFive
#print axioms SingleSpectrum.triangle_removal_drift_bounds
#print axioms SingleSpectrum.eventually_triangle_process_parameters
#print axioms SingleSpectrum.partialSpreadExistence
#print axioms SingleSpectrum.sparseBaseExistence
#print axioms SingleSpectrum.paper_main
