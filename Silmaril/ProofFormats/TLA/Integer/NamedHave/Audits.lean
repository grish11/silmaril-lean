module

import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples

/-! Transitive axiom audit of the named `HAVE` proofs of `ScopedGap` resolved by the shared
proof front end under the integer lowering profile, and of the rules they use. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedHave

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.sequencing_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.sequencing_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.naming_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.naming_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.exact_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.exact_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.implication_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.implication_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.stronger_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.stronger_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.only_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.only_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.wrong_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.wrong_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.changed_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.changed_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.unnamed_certificate_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.unnamed_certificate_unbound
