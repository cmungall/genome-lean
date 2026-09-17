import GenomeLean
import Lean.Util.CollectAxioms

open Lean

-- Audit the transitive logical dependencies of every library declaration.
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filter (fun (n, _) =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!
      moduleName == `GenomeLean || (`Genome).isPrefixOf moduleName
    | none => false)
  if names.isEmpty then
    throwError "No Genome declarations were found to audit."
  let (_, state) := ((names.forM (fun (n, _) => CollectAxioms.collect n)).run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in state.axioms do
    unless ax ∈ allowed do
      throwError "Unapproved axiom in Genome declarations: {ax}"
  logInfo m!"Audited {names.length} Genome declarations; only standard Lean axioms are used."
