import SingleSpectrum
import Lean.Util.CollectAxioms

/-! Audit every declaration owned by a project module, not just its namespace.

This audit deliberately uses the legacy, non-`module` import mode. Lean then
loads all transitively referenced modules, including their private data.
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
    name.toString == "SingleSpectrum" || name.toString.startsWith "SingleSpectrum."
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
