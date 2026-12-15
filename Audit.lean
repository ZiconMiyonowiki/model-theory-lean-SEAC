import SEAC
import Lean.Util.CollectAxioms

/-! # Check signatures and audit the complete local declaration graph -/

#check SEAC.seac_curve
#check SEAC.seac_ends
#check SEAC.ideal_curve
#check SEAC.curve_points
#check SEAC.seac_le_two
#check SEAC.seac_three_critical
#check SEAC.seac_flag_jumps_le_two
#check SEAC.FiniteRank.article102
#check SEAC.FiniteRank.cover_from_log
#check SEAC.FiniteRank.laurentI_of_II
#check SEAC.Curve.generic_point
#print SEAC.FiniteRank.Gunaydin
#print SEAC.FiniteRank.LaurentII

#print axioms SEAC.seac_curve
#print axioms SEAC.seac_ends
#print axioms SEAC.ideal_curve
#print axioms SEAC.curve_points
#print axioms SEAC.seac_le_two
#print axioms SEAC.seac_three_critical
#print axioms SEAC.seac_flag_jumps_le_two
#print axioms SEAC.FiniteRank.article102
#print axioms SEAC.FiniteRank.cover_from_log
#print axioms SEAC.FiniteRank.laurentI_of_II
#print axioms SEAC.Curve.generic_point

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

/- The following examples check the public hypotheses and conclusions,
including the quantifier order for arbitrary finite parameters. -/
section
open SEAC EAC21

variable {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)}

example (sc : SEAC.Rel.SC) (hn : 0 < n) (hv : EACOMA.Admissible V)
    (ha : a ∈ torus _) (hp : additiveDimension V = n) : Strong V a :=
  seac_dominant sc hn hv ha hp

example (sc : SEAC.Rel.SC) (g : FiniteRank.Gunaydin) (l : FiniteRank.LaurentII)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V = 1) (T : Set ℂ) (ht : T.Finite) :
    ∃ z, graph (expMap a) z ∈ V ∧
      ∀ P : AmbientPoly (Fin n), (P.coeffs : Set ℂ) ⊆ IntermediateField.adjoin ℚ T →
        (polyAt P (graph (expMap a) z) = 0 ↔ ∀ q ∈ V, polyAt P q = 0) := by
  obtain ⟨z,hz,hg,_⟩ := (seac_curve sc g l hn hv ha hp.le).finite T ht
  exact ⟨z,hz,hg⟩

end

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
