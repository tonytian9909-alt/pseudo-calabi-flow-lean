import Lean.Util.CollectAxioms
import Lean.Elab.Command
import PCF.Projection

/- Check the orbit construction independently of the global flow theorem. -/
set_option autoImplicit false
set_option warningAsError true
open Lean

-- Follow proofs through private helpers as well as public statements.
private def checkProof (env : Environment) (root : Name) (steps : Array Name)
    (geodesic : Bool := false) : Elab.Command.CommandElabM Unit := do
  let some info := env.checked.get.find? root | throwError "Missing {root}"
  unless info.isTheorem do throwError "Expected a theorem at {root}"
  let premises := info.type.getUsedConstants
  unless premises.contains `Kahler.ComplexCover.Form.GeodesicReferences == geodesic do
    throwError "Review the geodesic hypotheses of {root}"
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := env.checked.get.find? n | continue
    let some value := decl.value? (allowOpaque := true) | continue
    for d in value.getUsedConstants do
      let owner := privateToUserName d
      if (`PCF).isPrefixOf owner || (`Kahler).isPrefixOf owner then
        unless seen.contains d do todo := todo.push d
  for d in steps do
    unless seen.contains d do throwError "{root} no longer uses {d}"
  for d in #[`PCF.Flow.manifold_global_and_limit, `Kahler.ComplexCover.Form.ProperModulo] do
    if seen.contains d || premises.contains d then throwError "{root} now uses {d}"
  unless geodesic do
    for d in #[`Kahler.ComplexCover.Form.GeodesicReferences,
        `Kahler.ComplexCover.Form.MabuchiOrbitGeodesics,
        `Kahler.ComplexCover.Form.ChenGeodesicMinimum,
        `Kahler.ComplexCover.Form.DarvasLuComparison,
        `Kahler.ComplexCover.Form.LocallyKahler.orbit_midpoint] do
      if seen.contains d || premises.contains d then throwError "{root} now uses {d}"

run_cmd do
  let env ← getEnv
  let nearest := `Kahler.ComplexCover.Form.LocallyKahler.exists_nearest_of_orbit_cover
  let mid := `Kahler.ComplexCover.Form.LocallyKahler.orbit_midpoint
  checkProof env `PCF.Flow.manifold_orbit_projection #[nearest, `PCF.Flow.manifold_orbit_compact]
  checkProof env `PCF.Flow.manifold_orbit_holder #[`PCF.Flow.OrbitBounds.holder,
    `Kahler.Spatial.OnBalls.absorb, `Kahler.Spatial.OnBalls.fixed_peak_ball]
  checkProof env `PCF.Flow.manifold_projection_estimates #[`PCF.Flow.manifold_orbit_projection,
    `PCF.Flow.OrbitBounds.group_bound, `Kahler.length_bound_of_lipschitz_action]
  checkProof env `PCF.Flow.manifold_unique_projection #[nearest, mid,
    `Kahler.PseudoMetricOn.nearest_unique] true
  checkProof env `PCF.Flow.manifold_projection_gap #[mid, `Kahler.PseudoMetricOn.nearest_pythagorean,
    `Kahler.midpoint_lower_bound] true
  checkProof env `PCF.Flow.manifold_recenter #[`Kahler.ComplexCover.Form.LocallyKahler.recenter_increment,
    `Kahler.ComplexCover.Potential.Represents.mabuchi_cocycle]
  checkProof env `PCF.Flow.manifold_recenter_window #[`PCF.Flow.manifold_recenter,
    `PCF.Flow.uniform_low_energy, `Kahler.ComplexCover.Form.LocallyKahler.tendsto_nearest_uniform,
    `PCF.Flow.CoverModel.Analysis.compact_interior_family, `Kahler.Spatial.small_holder]

  checkProof env `PCF.Flow.manifold_projection_retraction #[
    `PCF.Flow.manifoldProjection, `PCF.Flow.manifold_orbit_compact,
    `Kahler.ComplexCover.Form.LocallyKahler.existsUnique_nearest_cscK,
    `Kahler.ComplexCover.Form.OrbitProjection.continuous,
    `Kahler.PseudoMetricOn.tendsto_nearest_of_tendsto] true
  checkProof env `PCF.Flow.manifold_projection_bounds #[`PCF.Flow.OrbitBounds.group_bound,
    `Kahler.ComplexCover.Form.OrbitProjection.gap]
  checkProof env `PCF.Flow.manifold_projection_window #[`PCF.Flow.recenter_window,
    `Kahler.ComplexCover.Form.OrbitProjection.centered,
    `Kahler.ComplexCover.Form.LocallyKahler.distanceL2_pull,
    `Kahler.ComplexCover.Form.OrbitProjection.energy,
    `Kahler.Spatial.small_holder]

-- Emit the actual import closure for packaging, including private imports.
run_cmd do
  let env ← getEnv
  let listing := (← IO.getEnv "PCF_MAIN_LIST") == some "1"
  let mut files : Nat := 0
  let mut count : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if #[`PCF, `PCF.Main, `PCF.ToricFlow].contains n ||
        (`ChenCheng).isPrefixOf n || (`ToricKahler).isPrefixOf n then
      throwError "Unexpected projection import {n}"
    unless (`Kahler).isPrefixOf n || (`PCF).isPrefixOf n || (`LCMA).isPrefixOf n do continue
    for i in data.imports do
      if (`Kahler).isPrefixOf n &&
          ((`PCF).isPrefixOf i.module || (`LCMA).isPrefixOf i.module) then
        throwError "Shared geometry {n} imports {i.module}"
    if listing then IO.println s!"SOURCE {n}"
    files := files + 1
    for decl in data.constants do
      if let .axiomInfo _ := decl then throwError "Local axiom {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{decl.name} depends on {ax}"
      if decl.isTheorem then count := count + 1
  if count == 0 then throwError "Empty projection audit"
  logInfo m!"PCF.Projection audit passed ({files} project modules, {count} theorem declarations including generated lemmas)."

#print axioms PCF.Flow.manifold_unique_projection
#print axioms PCF.Flow.manifold_projection_gap
#print axioms PCF.Flow.manifold_recenter_window
#print axioms PCF.Flow.manifold_projection_retraction
#print axioms PCF.Flow.manifold_projection_bounds
#print axioms PCF.Flow.manifold_projection_window
