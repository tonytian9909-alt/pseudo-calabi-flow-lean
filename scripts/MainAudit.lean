import Lean.Util.CollectAxioms
import Lean.Elab.Command
import PCF.Main

/- Run in the full project or the standalone main-line source archive.
The only application import must be the public entry point under test. -/
set_option autoImplicit false
set_option warningAsError true
open Lean

-- Record nested implications as well as outer binders. This detects a
-- convergence hypothesis moved in front of the existential for the flow.
private partial def signature (e : Expr) : List Name :=
  match e with
  | .forallE _ a t _ =>
    let premise := match a with
      | .forallE _ _ body _ => body.getAppFn.constName?.getD `quantified
      | _ => a.getAppFn.constName?.getD `space
    premise :: signature t
  | .letE _ _ _ t _ | .lam _ _ t _ | .mdata _ t => signature t
  | _ =>
    if e.isAppOf `Exists then `Exists :: signature e.appArg!
    else if e.isAppOf `And then `And ::
      (e.getAppArgs[0]!.getAppFn.constName?.getD `unknown) :: signature e.appArg!
    else [e.getAppFn.constName?.getD `unknown]

private def verifyType (env : Environment) (name : Name) (expected : List Name) :
    Elab.Command.CommandElabM Unit := do
  let some info := env.checked.get.find? name | throwError "Missing {name}"
  unless info.isTheorem && signature info.type == expected do
    throwError "Review the statement of {name}. Current signature is {signature info.type}"

run_cmd do
  let env ← getEnv
  let space := [`space, `TopologicalSpace, `CompactSpace, `T2Space, `ConnectedSpace,
    `MeasurableSpace, `BorelSpace]
  let metrics := [`ChartedSpace, `IsManifold, `Kahler.HermitianField, `Kahler.HermitianField,
    `Kahler.HermitianField.IsKahler, `Kahler.HermitianField.IsKahler, `Nonempty]
  let flow := [`Exists, `Exists, `And, `PCF.Flow.TangentFlow]
  let limit := [`Kahler.ComplexCover.Form.ProperModulo, `Exists, `Exists, `PCF.Flow.TangentLimit]
  let staticRefs := [`Kahler.ComplexCover.Form.DarvasPathBound,
    `Kahler.ComplexCover.Form.BermanMinimum, `Kahler.ComplexCover.Form.BermanUniqueness]
  verifyType env `PCF.Flow.manifold_global_and_limit
    (space ++ [`Nat] ++ metrics ++ [`LT.lt, `PCF.Flow.GlobalReferences] ++
      flow ++ [`PCF.Flow.FormLimitReferences] ++ limit)
  verifyType env `PCF.Flow.manifold_curve_global_and_limit
    (space ++ metrics ++ [`Kahler.ComplexCover.Potential.RiemannianHeat,
      `Kahler.Schauder.Lunardi, `Kahler.Schauder.Lunardi, `Kahler.ComplexCover.Form.YauEquation] ++
      flow ++ staticRefs ++ limit)
  verifyType env `PCF.Flow.manifold_higher_global_and_limit
    (space ++ [`Nat] ++ metrics ++ [`LE.le, `Kahler.ComplexCover.BallReference,
      `Kahler.ComplexCover.Potential.RiemannianHeat, `Kahler.ComplexCover.LiYauReference,
      `Kahler.DemaillyC2, `Kahler.ComplexCover.LiSchoen,
      `Kahler.Schauder.Lunardi, `Kahler.ComplexCover.Potential.NashSobolevAt,
      `Kahler.ComplexCover.Potential.ChenHeReference, `Kahler.ComplexCover.Form.YauEquation,
      `Kahler.ComplexCover.Form.YauEquation] ++ flow ++ staticRefs ++ limit)

  -- Keep each public convergence condition on the input form. Only
  -- the path comparison first applies a unit-volume homothety.
  for name in #[`PCF.Flow.manifold_global_and_limit, `PCF.Flow.manifold_curve_global_and_limit,
      `PCF.Flow.manifold_higher_global_and_limit] do
    let some info := env.checked.get.find? name | throwError "Missing {name}"
    Elab.Command.liftTermElabM do
      Meta.forallTelescope info.type fun xs body => do
        let some g ← xs.findM? fun x => return (← Meta.inferType x).isAppOf `Kahler.HermitianField
          | throwError "Missing background in {name}"
        let original (e : Expr) := e.isAppOf `Kahler.HermitianField.toForm && e.getAppArgs.contains g
        for head in if name == `PCF.Flow.manifold_global_and_limit then
            [`PCF.Flow.FormLimitReferences, `Kahler.ComplexCover.Form.ProperModulo]
            else staticRefs ++ [`Kahler.ComplexCover.Form.ProperModulo] do
          let some cond := body.find? (·.isAppOf head) | throwError "Missing {head}"
          if head == `Kahler.ComplexCover.Form.DarvasPathBound then
            let unit := cond.appArg!
            unless unit.isAppOf `Kahler.ComplexCover.Form.unitWedge && original unit.appArg! do
              throwError "{name} changed the unit-volume background"
          else unless cond.getAppArgs.any original do
            throwError "{name} no longer asks for {head} on the background metric"

-- Check proof-term dependencies, including private definitions. An
-- import alone does not witness use of a theorem in a proof.
private def proofs (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | continue
    let some v := info.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      let owner := privateToUserName d
      if (`PCF).isPrefixOf owner || (`LCMA).isPrefixOf owner || (`Kahler).isPrefixOf owner then
        unless seen.contains d do todo := todo.push d
      else
        seen := seen.insert d
  return seen

run_cmd do
  let env ← getEnv
  for (name,branch) in #[
      (`PCF.Flow.manifold_curve_global_and_limit, `PCF.Flow.GlobalReferences.curve_iff),
      (`PCF.Flow.manifold_higher_global_and_limit, `PCF.Flow.GlobalReferences.higher_iff)] do
    let some info := env.checked.get.find? name | throwError "Missing {name}"
    let some value := info.value? (allowOpaque := true) | throwError "Missing proof of {name}"
    for n in #[branch, `PCF.Flow.manifold_global_and_limit] do
      unless value.getUsedConstants.contains n do throwError "{name} no longer applies {n}"
  for (entry, base) in #[
      (`PCF.Flow.manifold_curve_of_volume, `PCF.Flow.manifold_curve_global_and_limit),
      (`PCF.Flow.manifold_higher_of_volume, `PCF.Flow.manifold_higher_global_and_limit)] do
    let some model := env.checked.get.find? base | throwError "Missing {base}"
    verifyType env entry ((signature model.type).map fun head =>
      if head == `Kahler.ComplexCover.Form.YauEquation then
        `Kahler.ComplexCover.Form.PositiveSlopeVolume else head)
    let used := proofs env entry
    for step in #[base, `Kahler.ComplexCover.Form.positiveSlopeVolume_iff_yauEquation,
        `Kahler.ComplexCover.Form.positive_ratio_iff,
        `Kahler.ComplexCoordinates.projected_ddc_eq_fundamental,
        `Kahler.ComplexCoordinates.fundamental_power_eq_iff_det,
        `Kahler.exteriorTwo_ratio_iff] do
      unless used.contains step do throwError "{entry} no longer uses {step}"
  let ricci := proofs env `PCF.Flow.CoverModel.Analysis.extend_of_ricci
  for step in #[`PCF.Flow.CoverModel.Analysis.extend_of_scalar_defect,
      `PCF.Flow.Model.InCharts.scalar_defect_of_ricci,
      `PCF.Flow.Model.InCharts.density_of_scalar_defect] do
    unless ricci.contains step do throwError "Missing continuation step {step}"
  let existence := proofs env `PCF.Flow.global_metric
  for n in #[`PCF.Flow.GlobalReferences.global, `PCF.Flow.NormalizedChart.global,
      `PCF.Flow.GlobalReferences.potentialEstimate, `PCF.Flow.CoverModel.Analysis.long_time] do
    unless existence.contains n do throwError "Missing existence step {n}"
  -- Follow the uniform restart back to the local construction, then
  -- check that the maximal solution is built from this short-time theory.
  for n in #[`PCF.ParabolicTheory.Operator.Chart.short_time, `PCF.ParabolicTheory.Operator.Ready.uniform,
      `PCF.Flow.ParabolicTheory.Realization.uniform, `PCF.Flow.CriterionInputs.localInputs,
      `PCF.Flow.CompactInputs.shortTime, `PCF.Flow.LocalInputs.localTheory] do
    unless existence.contains n do throwError "Missing local existence step {n}"
  -- The finite-time bound and the pressure estimate meet at the
  -- continuation criterion. They do not require any asymptotic data.
  for n in #[`PCF.Flow.Model.InCharts.waiting, `PCF.Flow.Estimates.finite_moment,
      `PCF.Flow.Estimates.finite_density, `LCMA.CoverEstimates.of_smooth,
      `LCMA.scaleResolvent_of_tested, `LCMA.UniformResolvent.traceEstimate,
      `PCF.Flow.Pressure.modulus, `PCF.ContinuationEstimates.GradientEstimates.gradient,
      `PCF.ContinuationEstimates.Analysis.c2_of_gradient, `PCF.ContinuationEstimates.criterion,
      `PCF.Flow.CriterionInputs.extend, `PCF.Flow.long_time_of_density] do
    unless existence.contains n do throwError "Missing estimate in the existence proof {n}"
  for n in #[`PCF.Flow.GlobalReferences.limit, `PCF.Flow.LimitReferences, `PCF.Flow.FormLimitReferences,
      `PCF.Flow.NormalizedChart.original_convergence, `PCF.Flow.NormalizedChart.ProperEnergy,
      `Kahler.ComplexCover.Form.ProperModulo, `Kahler.ComplexCover.Form.BermanMinimum.inClass,
      `Kahler.ComplexCover.Form.BermanUniqueness.inClass] do
    if existence.contains n then throwError "Existence now uses {n}"
  -- Track external theorem *uses* at the boundary of the local proof graph.
  -- A bare import, or going back to an assumed point extension, fails this check.
  for n in #[`Kahler.ComplexCover.pointL2, `Kahler.pointExtension_chart,
      `Kahler.ContinuousPSHOn.toExtension, `Kahler.pointExtension_unit,
      `KahlerExtension.hasRegularHyperplaneExtension_one,
      `KahlerExtension.HasRegularHyperplaneExtension.all_open,
      `KahlerExtension.HasHyperplaneExtension.flag] do
    unless existence.contains n do throwError "Missing point extension step {n}"
  for n in #[`Kahler.DemaillyPoint, `Kahler.DemaillyPointAt, `Kahler.DemaillyPoint.pointL2] do
    if existence.contains n then throwError "Unexpected logarithmic extension input {n}"
  for (adapter, result) in #[
      (`Kahler.d2_nonneg, `TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin),
      (`Kahler.MatrixCalculus.realMetricForm_gram, `TauCeti.re_leviForm_apply),
      (`Kahler.MatrixCalculus.realMetricForm_gram, `TauCeti.im_leviForm_apply),
      (`Kahler.MatrixCalculus.normalizing_frame,
        `CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self),
      (`Kahler.choose_mul_integral_bernsteinFactor, `Complex.betaIntegral_eq_Gamma_mul_div)] do
    unless (proofs env adapter).contains result do
      throwError "{adapter} no longer uses {result}"
  let equation := proofs env `PCF.Flow.TangentFlow.curvatureAt
  for n in #[`PCF.Flow.ScalarFlowAt.iff_pressure, `PCF.Flow.ScalarFlowAt.iff_curvature] do
    unless equation.contains n do throwError "Missing velocity identity {n}"
  -- Inspect the convergence branch itself. A high-order estimate used
  -- only in a separate application would not suffice here.
  let convergence := proofs env `PCF.Flow.GlobalReferences.limit
  for n in #[`PCF.Flow.CoverModel.Analysis.restart_smoothing,
      `PCF.Flow.CoverModel.Analysis.higher_by_restart, `PCF.Flow.CoverModel.HigherData.higher,
      `PCF.Flow.CompactInputs.global_and_convergence_of_stability,
      `PCF.Flow.Gauge.late_density, `PCF.Flow.ParabolicTheory.StrongInputs.regular_windows,
      `PCF.Flow.ParabolicTheory.Limits.cluster, `PCF.Flow.ParabolicTheory.Reference.tail,
      `PCF.Flow.ParabolicTheory.StrongInputs.positive, `PCF.Flow.CscKLimit.with_initial] do
    unless convergence.contains n do throwError "Missing convergence step {n}"
  let main := proofs env `PCF.Flow.manifold_global_and_limit
  for n in #[`PCF.Flow.global_metric, `PCF.Flow.GlobalReferences.limit,
      `PCF.Flow.UniqueMetricFlow.tangentFlow, `PCF.Flow.TangentFlow.limit,
      `PCF.Flow.FormLimitReferences.toLocal, `PCF.Flow.GlobalReferences.poisson,
      `Kahler.ComplexCover.Form.LocallyKahler.properModulo_iff,
      `Kahler.ComplexCover.Form.LocallyKahler.bermanMinimum,
      `Kahler.ComplexCover.Form.LocallyKahler.bermanUniqueness,
      `Kahler.ComplexCover.Form.LocallyKahler.darvasPathBound,
      `PCF.Flow.NormalizedChart.original_convergence, `PCF.Flow.CscKLimitOn.covariant] do
    unless main.contains n do throwError "Missing main proof step {n}"
  logInfo "Checked the dimension split, hypothesis order and proof dependencies."

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let listing := (← IO.getEnv "PCF_MAIN_LIST") == some "1"
  let mut count : Nat := 0
  let mut files : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if (`ChenCheng).isPrefixOf n || (`ToricKahler).isPrefixOf n ||
        #[`PCF, `PCF.ToricFlow, `PCF.Regularity, `Kahler.Lieberman].contains n then
      throwError "Unexpected main-line import {n}"
    if n == `PCF.Projection || (`PCF.Stability.Projection).isPrefixOf n ||
        n == `Kahler.PathDistance.MabuchiReferences then
      throwError "Orbit projection entered the main import closure via {n}"
    unless (`Kahler).isPrefixOf n || (`LCMA).isPrefixOf n || (`PCF).isPrefixOf n do continue
    for i in data.imports do
      if (`Kahler).isPrefixOf n &&
          ((`LCMA).isPrefixOf i.module || (`PCF).isPrefixOf i.module) then
        throwError "Shared geometry {n} imports {i.module}"
      if (`LCMA).isPrefixOf n && (`PCF).isPrefixOf i.module then
        throwError "Elliptic theory {n} imports {i.module}"
      if ((`PCF.W1pEstimate.Static).isPrefixOf n || n == `PCF.W1pEstimate.Modulus) &&
          (`PCF).isPrefixOf i.module && !(`PCF.W1pEstimate.Static).isPrefixOf i.module &&
          i.module != `PCF.W1pEstimate.Modulus then
        throwError "Static calculation {n} imports {i.module}"
    if listing then IO.println s!"SOURCE {n}"
    files := files + 1
    for decl in data.constants do
      if let .axiomInfo _ := decl then throwError "Local axiom {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do throwError "{decl.name} depends on {ax}"
      if decl.isTheorem then count := count + 1
  if count == 0 then throwError "Empty project audit"
  logInfo m!"PCF.Main audit passed ({files} project modules, {count} theorem declarations including generated lemmas)."

#print axioms PCF.Flow.TangentFlow.potential_iff
#print axioms PCF.Flow.TangentLimit.potential_iff
#print axioms Kahler.ComplexCover.pointL2
#print axioms PCF.Flow.TangentFlow.curvatureAt
#print axioms PCF.Flow.manifold_global_and_limit
#print axioms PCF.Flow.manifold_curve_global_and_limit
#print axioms PCF.Flow.manifold_higher_global_and_limit

#print axioms PCF.Flow.manifold_curve_of_volume
#print axioms PCF.Flow.manifold_higher_of_volume
#print axioms PCF.Flow.CoverModel.Analysis.extend_of_ricci
#print axioms PCF.Flow.CoverModel.Analysis.ricci_window
