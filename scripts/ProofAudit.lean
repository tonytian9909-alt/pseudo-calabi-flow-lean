import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Auditing a proof and its import closure

The checks use two different graphs. Import edges enforce separation of the
libraries. Constants in proof terms witness actual use of the estimates.
Keep this module independent of all mathematical imports.
-/
set_option autoImplicit false
open Lean
namespace ProofAudit

private def elliptic (n : Name) : Bool := (`LCMA).isPrefixOf n

private def project (n : Name) : Bool :=
  (`Kahler).isPrefixOf n || elliptic n || (`PCF).isPrefixOf n

private def spatial (n : Name) : Bool :=
  (`PCF.W1pEstimate.Static).isPrefixOf n || n == `PCF.W1pEstimate.Modulus

/-- Follow private helpers and opaque proofs, recording the first external
    declarations reached on each path. A mere import does not count. -/
def proofs (env : Environment) (root : Name) : NameSet := Id.run do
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
      if project (privateToUserName d) then
        unless seen.contains d do todo := todo.push d
      else
        seen := seen.insert d
  return seen

private def checkImport (src dst : Name) : Elab.Command.CommandElabM Unit := do
  if (`Kahler).isPrefixOf src && (elliptic dst || (`PCF).isPrefixOf dst) then
    throwError "Shared geometry {src} imports {dst}"
  if elliptic src && (`PCF).isPrefixOf dst && !elliptic dst then
    throwError "Elliptic theory {src} imports {dst}"
  if spatial src && (`PCF).isPrefixOf dst && !spatial dst then
    throwError "Static calculation {src} imports {dst}"

/-- Audit every local declaration in this entry point's actual import
    closure, including private imports and generated lemmas. A forbidden
    module is rejected even if it is outside the project namespaces. -/
def checkClosure (root : Name) (forbidden : Name → Bool) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let listing := (← IO.getEnv "PCF_MAIN_LIST") == some "1"
  unless env.header.moduleNames.contains root do throwError "Missing root module {root}"
  let mut files : Nat := 0
  let mut count : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if (`ChenCheng).isPrefixOf n || (`ToricKahler).isPrefixOf n ||
        n == `PCF.ToricFlow || forbidden n then
      throwError "Unexpected import {n} in {root}"
    unless project n do continue
    for i in data.imports do checkImport n i.module
    if listing then IO.println s!"SOURCE {n}"
    files := files + 1
    for decl in data.constants do
      if let .axiomInfo _ := decl then throwError "Local axiom {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{decl.name} depends on {ax}"
      if decl.isTheorem then count := count + 1
  if count == 0 then throwError "Empty audit of {root}"
  logInfo m!"{root} audit passed ({files} project modules, {count} theorem declarations including generated lemmas)."

end ProofAudit
