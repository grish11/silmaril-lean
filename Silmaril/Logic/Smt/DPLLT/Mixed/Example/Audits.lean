module

import Silmaril.Logic.Smt.DPLLT.Mixed.Example.Thms

/-! Transitive axiom audit of the mixed Boolean/linear integer example and its seam. -/

open Silmaril.Logic.Smt.DPLLT

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.clausal_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.clausal_unsat

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.integral_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.integral_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.refutation_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.erased_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.erased_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.weaker_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.weaker_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.boolean_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.boolean_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.problem_unsat_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.problem_unsat_of_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Arith.checkClause_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Arith.checkClause_sound

/-- info: 'Silmaril.Logic.Smt.DPLLT.Arith.checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Arith.checker

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.clausalReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.clausalReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.sourceReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.sourceReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.checker

/-- info: 'Silmaril.Logic.SoundChecker.sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Silmaril.Logic.SoundChecker.sum
