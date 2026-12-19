import RequestProject.Yau
#print Yau.AGVTheorem148For
#print Yau.Lemma34For
#print Yau.Germ.tjurina
#print Yau.Germ.pieceRat
#print Yau.IsIsolatedCriticalPointAt

#check Yau.Germ.yau_rational_germ_of_agv148
#print axioms Yau.Germ.yau_rational_germ_of_agv148

#check Yau.Germ.yau_germ_of_agv148
#print axioms Yau.Germ.yau_germ_of_agv148

#check Yau.yau_conjecture_of_agv148
#print axioms Yau.yau_conjecture_of_agv148

#check Yau.yau_analytic_moduli_of_agv148
#print axioms Yau.yau_analytic_moduli_of_agv148

#check Yau.graded_splitting
#print axioms Yau.graded_splitting

#check Yau.Setup.cubic
#print axioms Yau.Setup.cubic

#check Yau.splitting_critical
#print axioms Yau.splitting_critical

#check Yau.Setup.potential_bijection
#print axioms Yau.Setup.potential_bijection

#check Yau.potential_linear
#print axioms Yau.potential_linear

#check Yau.stable_potential
#print axioms Yau.stable_potential

#check Yau.Setup.minimum_full
#print axioms Yau.Setup.minimum_full

#check Yau.Germ.quadratic_presentation
#print axioms Yau.Germ.quadratic_presentation

#check Yau.Setup.hessY_det_ne_zero
#print axioms Yau.Setup.hessY_det_ne_zero

#check Yau.Setup.square
#print axioms Yau.Setup.square

#check Yau.Germ.series_noetherian
#print axioms Yau.Germ.series_noetherian

#check Yau.Germ.regular_last
#print axioms Yau.Germ.regular_last

#check Yau.Germ.colength_eq
#print axioms Yau.Germ.colength_eq

#check Yau.Germ.analytic_square
#print axioms Yau.Germ.analytic_square

#check Yau.Germ.analytic_family
#print axioms Yau.Germ.analytic_family

#check Yau.Germ.geometric_family
#print axioms Yau.Germ.geometric_family

#check Yau.lemma34_of_agv148
#print axioms Yau.lemma34_of_agv148

#check Yau.Germ.square_of_agv148
#print axioms Yau.Germ.square_of_agv148

#check Yau.Germ.radical_of_agv148
#print axioms Yau.Germ.radical_of_agv148

#check Yau.graded_orbit
#print axioms Yau.graded_orbit

#check Yau.Setup.quotient_reduced
#print axioms Yau.Setup.quotient_reduced

#check Yau.Components.finite_decomposition
#print axioms Yau.Components.finite_decomposition

#check Yau.local_milnor
#print axioms Yau.local_milnor

#check Yau.radical_jacobianIdeal_eq_idealOfVars
#print axioms Yau.radical_jacobianIdeal_eq_idealOfVars

#check Yau.milnorAlgebraEquivAnalytic_mk
#print axioms Yau.milnorAlgebraEquivAnalytic_mk

#check Yau.syzygy
#print axioms Yau.syzygy

#check Yau.syzygy_unique
#print axioms Yau.syzygy_unique

#check Yau.derivation_mem_maximalIdeal
#print axioms Yau.derivation_mem_maximalIdeal

#check Yau.Setup.full_lift
#print axioms Yau.Setup.full_lift

#check Yau.yau_conjecture_moduli_algebra
#print axioms Yau.yau_conjecture_moduli_algebra

#check Yau.yau_conjecture_rational_weights
#print axioms Yau.yau_conjecture_rational_weights

#check Yau.agvTheorem148_zero_variables
#print axioms Yau.agvTheorem148_zero_variables

#check Yau.agvTheorem148_one_variable
#print axioms Yau.agvTheorem148_one_variable

-- Check the union of dependencies of all project theorems, including
-- generated theorem declarations, with a shared visited set.
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RequestProject).isPrefixOf mod then
      count := count + 1
      for ci in data.constants do
        match ci with
        | .thmInfo t => roots := roots.push t.name
        | .axiomInfo a => throwError "Project axiom {a.name}"
        | _ => pure ()
  if roots.isEmpty then throwError "No project theorem declarations found"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  logInfo m!"Project modules {count}, theorem declarations {roots.size}, axioms {state.axioms}"
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
