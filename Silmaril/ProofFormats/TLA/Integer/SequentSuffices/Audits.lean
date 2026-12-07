module

import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
import Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the `ScopedGap` proof whose unnamed `SUFFICES ASSUME H PROVE F`
uses the conditional in its justification and `H` in the rest of the block, read under
`LeafScope.LeafPolicy.sequent`, and of the shared rules and the cut it uses; then of the named
`SUFFICES ASSUME H PROVE F` proofs of `NamedSequentSuffices.Examples`, their named cut and their
Lean refutations. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_plain

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.not_names_assumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.not_names_assumed

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_sequent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_sequent

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_sufficesSequent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_sufficesSequent

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Proof.valid_of_scopedEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Proof.valid_of_scopedEvidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.evidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.decided

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_conditional

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_opens

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.only_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.only_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.only_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.only_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.wrong_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.wrong_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.swapped_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.swapped_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.swapped_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.swapped_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.changed_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.changed_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.changed_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.changed_qed_unbound

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedAssumingSequent_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedAssumingSequent_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedOpening_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedOpening_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedSufficesSequent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedSufficesSequent

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_meanings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_meanings

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.meanings_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.meanings_differ

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.plain_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.plain_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.plain_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.plain_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyJustification_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyJustification_admit

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.counter_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.counter_sorted

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.counter_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.counter_sat

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyJustification_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyJustification_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyQed_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyQed_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.usedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.usedOnly_invalid
