import LeanExport.Basic

/-!
# Full project export

Invoke the exporter shipped with Lean 4 on every declaration of every
local and vendored module. Selecting by the module of origin also includes
private declarations and generated auxiliary lemmas. Each root is exported
with its transitive dependencies. The resulting NDJSON goes to stdout.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Equilateral}] {}
  let mut roots : Array Name := #[]
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Equilateral).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m then
      modules := modules + 1
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw <| IO.userError s!"Cannot export {ci.name} from {m} as a checked declaration"
        roots := roots.push ci.name
  for name in [`Equilateral.construct_coordinates, `Equilateral.construct_rational_coordinates,
               `Equilateral.growth_law, `Equilateral.classification] do
    unless roots.contains name do
      throw <| IO.userError s!"Missing public result {name}"
  IO.eprintln s!"Exporting {roots.size} declarations from {modules} modules and their dependencies."
  LeanExport.dumpEnv env (some roots.toList)
