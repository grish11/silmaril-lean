module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Read

/-! Typed Scan agreement for independently admitted singleton view files.
Equality of binary slots is equality of octets. Text slots retain exact
strings. File offsets, variadic buffers and batch cuts belong to native
readback. The two logical limits alone do not determine admission. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ByteView

open Silmaril.Relational Arrow.BinaryView V2.ByteView
open Arrow (FileBlock Limits)

/-- Height counts every nullable slot. -/
theorem height (out : File.Observed) : (observe out).rowCount = (flat out).length :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.height out

/-- Recover the ordered typed slots, including null and present empty. -/
theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.slots out i

/-- The field name, nullability and view kind must match even at zero height.
After identifying the kinds, HEq is ordinary list equality at that kind. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      (flat a).length = (flat b).length ∧ HEq (flat a) (flat b) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.same_iff a b

/-- Each checked position repeats the entire field and its typed slots.
Zero projected columns still retain the original height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = (observe out).rowCount ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.projection out p

/-- At positive projected width equality retains the whole singleton observation.
At zero width the only remaining comparison is height. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      (observe a).rowCount = (observe b).rowCount ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.project_iff a b p q

variable {ipc other : Limits} {limits more : Column.Limits} {input data : KBytes}
  {ix : File.Index} {a b : File.Observed}

/-- Keep whole and indexed native results, including empty cuts and absent ordinals. -/
theorem native (h : Admitted ipc limits input a) :
    File.read ipc limits input = .ok a ∧ ∀ i, File.readAt ipc limits input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.native h

/-- The converse requires both the original index and all visited frames. -/
theorem admitted_iff (w : File.IndexAt ipc input ix)
    (frames : ∀ block ∈ ix.blocks, File.Framed ipc limits.dataBuffers input ix.field block) :
    Admitted ipc limits input a ↔ File.read ipc limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.admitted_iff w frames

/-- Bind the exact ordered block vector and each original node, variadic
count address, descriptor sequence and typed native payload through BlockAt. -/
theorem physical (w : File.IndexAt ipc input ix) (h : Admitted ipc limits input a) :
    a.field = ix.field ∧ a.batches.map File.Record.block = ix.blocks ∧
      List.Forall₂ (File.BlockAt ipc limits input a.field) ix.blocks a.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.physical w h

/-- No admitted record can be skipped by kind selection. Matching the field
recovers the logical values of that record with its exact height and byte charge. -/
theorem record {f : Schema.Field} {block : FileBlock} {rec : File.Record}
    (wire : File.BlockAt ipc limits input f block rec) :
    rec.field = f ∧ HEq (piece f.kind rec) (logical rec.field.kind rec.values) ∧
      (piece f.kind rec).length = rec.node.length ∧ visible f.kind (piece f.kind rec) = rec.output :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.record wire

/-- Native height and logical output charge count every visible occurrence. -/
theorem charges (h : Admitted ipc limits input a) :
    (observe a).rowCount = File.rows a.batches ∧ visible a.field.kind (flat a) = File.output a.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.charges h

/-- Compare actual reader results only after independent admission of both files. -/
theorem common_iff (left : Admitted ipc limits input a) (right : Admitted other more data b) :
    (File.read ipc limits input).map observe = (File.read other more data).map observe ↔
      a.field = b.field ∧ File.rows a.batches = File.rows b.batches ∧ HEq (flat a) (flat b) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.common_iff left right

/-- Agreement fixes both cumulative charges. Physical descriptors can differ. -/
theorem visible_eq (left : Admitted ipc limits input a) (right : Admitted other more data b)
    (eq : observe a = observe b) :
    File.rows a.batches = File.rows b.batches ∧ File.output a.batches = File.output b.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.visible_eq left right eq

/-- Whole-file logical caps bound height and the total visible byte length. -/
theorem bounds (h : Admitted ipc limits input a) :
    (observe a).rowCount ≤ limits.rows ∧ visible a.field.kind (flat a) ≤ limits.outputBytes :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.bounds h

/-- Keep IPC and all other column limits fixed. For an already admitted file,
a tighter row and output allowance admits exactly the original result if both totals fit. -/
theorem tighten_iff (h : Admitted ipc limits input a) {n m : Nat}
    (hr : n ≤ limits.rows) (ho : m ≤ limits.outputBytes) :
    Admitted ipc { limits with rows := n, outputBytes := m } input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ visible a.field.kind (flat a) ≤ m :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.tighten_iff h hr ho

/-- Every independently framed original block must also meet its physical
region-byte limit, including unused bytes. This limit is per record. -/
theorem buffer_bound (w : File.IndexAt ipc input ix) (h : Admitted ipc limits input a)
    {block : FileBlock} (mem : block ∈ ix.blocks)
    (fr : File.Frame ipc limits.dataBuffers input ix.field block) :
    fr.frame.buffers.byteCount ≤ limits.bufferBytes :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.buffer_bound w h mem fr

/-- After both admissions under common limits, equal observations survive
exactly the same tightenings of the two cumulative logical limits. -/
theorem tighten_agree (left : Admitted ipc limits input a) (right : Admitted ipc limits data b)
    (eq : observe a = observe b) {n m : Nat} (hr : n ≤ limits.rows) (ho : m ≤ limits.outputBytes) :
    Admitted ipc { limits with rows := n, outputBytes := m } input a ↔
      Admitted ipc { limits with rows := n, outputBytes := m } data b :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.tighten_agree left right eq hr ho

end Silmaril.Formats.Feather.Lattice.Lossless.ByteView
