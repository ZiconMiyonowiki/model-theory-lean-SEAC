import SEAC
import Lean.Util.CollectAxioms

/-! # Check signatures and audit the complete local declaration graph -/

#check SEAC.seac_dominant
#check SEAC.ideal_dominant
#check SEAC.Strong.ideal
#check SEAC.Strong.finite
#check SEAC.Strong.dense
#check SEAC.strong_of_strict
#check SEAC.dominant_points
#check SEAC.extensions
#check SEAC.Ax.uniform_all
#check SEAC.Pos.cover_plane
#check SEAC.Geo.avoid_bad
#check SEAC.Func.uniform_basis
#check SEAC.Height.short_relation
#check EACOMA.target_iff_geometric
#check EACOMA.eval_swap

#print axioms SEAC.seac_dominant
#print axioms SEAC.ideal_dominant
#print axioms SEAC.dominant_points
#print axioms SEAC.extensions
#print axioms SEAC.Ax.uniform_all
#print axioms SEAC.Pos.cover_plane
#print axioms SEAC.Geo.avoid_bad
#print axioms SEAC.Func.uniform_basis
#print axioms SEAC.Height.short_relation
#print axioms EACOMA.target_iff_geometric

open Lean in
run_cmd do
  let env ← getEnv
  let ok := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut used := NameSet.empty
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`SEAC).isPrefixOf m || (`EACOMA).isPrefixOf m || (`EAC21).isPrefixOf m then
      modules := modules + 1
      for c in env.header.moduleData[i]!.constants do
        let axs ← collectAxioms c.name
        for ax in axs do
          used := used.insert ax
          unless ok.contains ax do
            throwError "forbidden axiom {ax} in {m}, declaration {c.name}"
        decls := decls + 1
        if c.isTheorem then
          theorems := theorems + 1
  if modules == 0 || decls == 0 then
    throwError "empty audit"
  logInfo m!"AUDIT PASS {modules} modules, {decls} declarations, {theorems} theorems. Allowed axioms in use {used.toList}"
