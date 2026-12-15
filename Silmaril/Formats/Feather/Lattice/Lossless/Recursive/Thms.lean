module

public import Silmaril.Formats.Feather.Lattice.Lossless.Recursive.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive.Agreement

/-! Eager typed observations of independently admitted recursive files.
[Field declarations](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L520-L542)
index nullable signed and nested slots. [List spans](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L558)
and masked words remain part of physical admission. Projection and
filtering operate on the complete trace without relaxing any limit. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Recursive

open Silmaril.Relational
open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Arrow.RecursiveSchema.Stream.Events (Signature Value signature declarations fieldName
  eraseBatch eraseRow projectObservation projectTrace)
open V2.Recursive.Position (IndexAt)
open V2.Recursive.File (Selected)
open V2.Recursive.File.Traversal (Counts Failure Ordered Framed Fits total cuts)

variable {limits : Limits} {cap : Counts} {input : KBytes} {schema : Schema}
  {fs : List Field} {xs : List Selected}

/-- Independent admission suffices for the existing recursive event type. -/
theorem typed (a : Admitted limits cap input schema xs) : Typed schema.fields xs :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.typed a

/-- Publish exactly one complete typed trace with EOS. -/
theorem eager_eq (a : Admitted limits cap input schema xs) :
    eager limits cap input = .ok ⟨signature schema.fields, trace schema.fields xs (typed a)⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.eager_eq a

/-- Every failure, including any native prefix, is an unchanged outer
error. No typed batches are published on this path. -/
theorem error_iff (e : Failure) :
    eager limits cap input = .error e ↔ V2.Recursive.File.Traversal.read limits cap input = .error e :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.error_iff e

/-- The converse needs the original index and independent structural
frames. It assumes neither semantic success nor cumulative admission. -/
theorem eager_iff {bs : List Arrow.FileBlock} (ix : IndexAt limits.schema input schema bs)
    (frames : Framed limits schema input bs) (result : Σ sig : Signature, Trace sig) :
    eager limits cap input = .ok result ↔ ∃ xs, Ordered limits schema input bs xs ∧
      Fits cap (total xs) ∧ ∃ h : Typed schema.fields xs,
        result = ⟨signature schema.fields, trace schema.fields xs h⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.eager_iff ix frames result

/-- Each batch erases exactly to the native nullable rows and count. -/
theorem batches (h : Typed fs xs) :
    (trace fs xs h).batches.map eraseBatch = xs.map Selected.observation :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.batches h

/-- Collection preserves ordered nested values, including null versus
present empty and signed Int32 versus Int64. -/
theorem flattened (h : Typed fs xs) :
    (trace fs xs h).rows.map eraseRow = flat xs :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.flattened h

/-- Retain optional names and full positional declarations even without
records. Every native cut remains in the trace, including zero. -/
theorem shape (h : Typed fs xs) :
    declarations (signature fs) = fs.map (fun f => (fieldName f, f)) ∧
      (trace fs xs h).batches.map (·.rowCount) = cuts xs ∧
      (trace fs xs h).collect.table.rowCount = (total xs).rows :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.shape h

/-- Collected event equivalence on independently admitted files ignores
physical storage and batch boundaries. Both terminal outcomes are EOS. -/
theorem agreement {other : Schema} {ys : List Selected} {lim : Limits} {budget : Counts} {data : KBytes}
    (a : Admitted limits cap input schema xs) (b : Admitted lim budget data other ys) :
    Arrow.Events.EventStream.Equivalent (eager limits cap input) (eager lim budget data) ↔
      schema = other ∧ flat xs = flat ys :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.agreement a b

/-- Exact Scan equality retains the complete schema and ordered rows.
No equality of native charges or cuts follows. -/
theorem tables_iff {other : Schema} {ys : List Selected} {lim : Limits} {budget : Counts} {data : KBytes}
    (a : Admitted limits cap input schema xs) (b : Admitted lim budget data other ys) :
    (trace schema.fields xs (typed a)).collect.table = (trace other.fields ys (typed b)).collect.table ↔
      schema = other ∧ flat xs = flat ys :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.tables_iff a b

/-- Bounded positional projection permits reordering, repetition and
zero columns. It preserves native cuts and total height. -/
theorem projected (h : Typed fs xs) (p : Scan.Projection (signature fs)) :
    let t := projectTrace p (trace fs xs h)
    t.batches.map eraseBatch = xs.map (fun x => projectObservation p x.observation) ∧
      t.batches.map (·.rowCount) = cuts xs ∧ t.rows = p.project (trace fs xs h).rows ∧
      t.collect.table.rowCount = (total xs).rows ∧ t.termination = .eos :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.projected h p

/-- The predicate sees the full row before projection. Only some true
keeps it. Batches remain in order, with one new cut per original batch. -/
theorem filtered (h : Typed fs xs) (p : Scan.Projection (signature fs))
    (pred : Scan.Predicate (signature fs) Value) :
    let t := trace fs xs h
    let kept := t.scan p pred
    kept.rows = p.project (Scan.select pred t.rows) ∧
      kept.collect.table.rowCount = (Scan.select pred t.rows).length ∧
      kept.batches.map (·.rowCount) = t.batches.map (fun e => (Scan.select pred e.toRows).length) ∧
      kept.termination = .eos :=
  Proofs.Formats.Feather.Lattice.Lossless.Recursive.filtered h p pred

end Silmaril.Formats.Feather.Lattice.Lossless.Recursive
