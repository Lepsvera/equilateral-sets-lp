import Equilateral
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean scripts/Audit.lean` after building the project.
Check all declarations in every imported project and vendored module.
Using the module of origin also covers private and generated declarations.
-/
open Lean Elab Command

run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  -- A source file accidentally disconnected from Equilateral.lean must fail
  -- the audit, even when all the remaining modules pass.
  let roots : Array (System.FilePath × Nat) :=
    #[("Equilateral", 0), ("vendor/fixed-point-theorems/FixedPointTheorems", 2)]
  let mut sources : Nat := 1  -- the root import itself
  for (root, skip) in roots do
    for path in ← root.walkDir do
      if path.extension == some "lean" then
        let m := (String.intercalate "." ((path.withExtension "").components.drop skip)).toName
        unless env.header.moduleNames.contains m do
          throwError "Not imported by Equilateral.lean: {path}"
        sources := sources + 1
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Equilateral).isPrefixOf m || (`FixedPointTheorems).isPrefixOf m then
      modules := modules + 1
      for ci in data.constants do
        constants := constants + 1
        if ci.isTheorem then theorems := theorems + 1
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial declaration in {m}: {ci.name}"
        if ci.isAxiom then
          throwError "Axiom declared in {m} by {ci.name}"
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {ci.name} from {m}"
  unless modules == sources && theorems > 0 do
    throwError "Found {sources} Lean sources but checked {modules} modules and {theorems} theorems"
  logInfo m!"Checked {constants} declarations ({theorems} theorems) in {modules} modules."

#print axioms brouwer_fixed_point
#print axioms Equilateral.miranda_rect
#print axioms Equilateral.CharacterTables.example_configuration
#print axioms Equilateral.interval_pair
#print axioms Equilateral.interval_distance
#print axioms Equilateral.Lower.scalar_profiles
#print axioms Equilateral.Higher.StageRows.uniform_solution
#print axioms Equilateral.Higher.Isolation.Room.separate_of_failure
#print axioms Equilateral.Upper.logarithmic_mesh
#print axioms Equilateral.construct
#print axioms Equilateral.construct_rational
#print axioms Equilateral.simplex_metric
#print axioms Equilateral.cube
#print axioms Equilateral.number_spec
#print axioms Equilateral.Upper.logarithmic_all
#print axioms Equilateral.logarithmic_growth
#print axioms Equilateral.superlinear
#print axioms Equilateral.linear_growth
#print axioms Equilateral.rational_maximum
#print axioms Equilateral.exact_two_four
#print axioms Equilateral.exact_infty
#print axioms Equilateral.Higher.Packet.profile_zero_integer
#print axioms Equilateral.Higher.odd_dilates
#print axioms Equilateral.Higher.four_site_example
#print axioms Equilateral.logarithmic_theta
#print axioms Equilateral.linear_theta
#print axioms Equilateral.ratio_tendsto
#print axioms Equilateral.rational_superlinear
#print axioms Equilateral.classification
#print axioms Equilateral.construct_coordinates
#print axioms Equilateral.construct_rational_coordinates
#print axioms Equilateral.growth_law
