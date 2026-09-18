import Tests.All
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

-- Audit transitive logical dependencies using source-module ownership, which also
-- includes private declarations and definitions outside a domain's namespace.
run_cmd do
  let env ← getEnv
  let manifestPath := (← IO.getEnv "GENOMELEAN_AUDIT_MANIFEST").getD
    ".lake/first-party-modules.txt"
  let manifest ← IO.FS.readFile manifestPath
  let modules := (manifest.splitOn "\n").filterMap fun line =>
    if line.isEmpty then none else some line.toName
  if modules.isEmpty then
    throwError "No source modules were listed; run the library or documentation check to generate the audit inventory."
  for moduleName in modules do
    unless moduleName ∈ env.header.moduleNames do
      throwError "First-party module is missing from the audit environment: {moduleName}"
  let names := env.constants.toList.filter (fun (n, _) =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!
      moduleName ∈ modules
    | none => false)
  if names.isEmpty then
    throwError "No first-party declarations were found to audit."
  let (_, state) := ((names.forM (fun (n, _) => CollectAxioms.collect n)).run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in state.axioms do
    unless ax ∈ allowed do
      throwError "Unapproved axiom in first-party declarations: {ax}"
  logInfo m!"Audited {names.length} declarations across {modules.length} first-party modules; only standard Lean axioms are used."
