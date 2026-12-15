module

public import Silmaril.Formats.Feather.Lattice.Lossless.MapInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.MapInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.MapInt32.Read

/-! Logical equality after independent file admission. The
[List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L556)
permits nonempty segments beneath null parents. Corresponding Map
observations can have different physical entry counts and batch cuts.
These laws do not certify key uniqueness or sorting. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.MapInt32

open Silmaril.Relational V2.MapInt32
open Arrow.ListInt32 hiding Field
open V2.MapInt32.File (parents entries)

/-- The singleton Map and variable List tags differ even with no rows. -/
theorem schema_ne_list (out : File.Observed) (f : Arrow.ListInt32.Field) :
    mapSchema (observe out).schema ≠ listSchema f :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.schema_ne_list out f

/-- Map and Struct have distinct tags even with matching names. -/
theorem schema_ne_struct (out : File.Observed) (f : Arrow.StructInt32.Field) :
    mapSchema (observe out).schema ≠ structSchema f :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.schema_ne_struct out f

/-- Flattening counts every parent, including null and empty maps. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.height out

/-- All four names and keysSorted remain significant even with no records.
Each slot preserves its parent option, pair order, duplicates and nullable values. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.same_iff a b

/-- Each checked copy retains the entire Map field and its ordered slots.
Zero projected columns still retain the original parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.projection out p

/-- At equal positive widths, projected observations agree exactly when the
original observations agree.
With zero projected columns only the heights must agree. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover every original batch and indexed result, including empty cuts. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.native h

/-- The reader converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.admitted_iff w

/-- Compare successful reads after both independent admissions. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.common_iff left right

/-- The whole read charges all parents and physical entries. -/
theorem bounds (h : Admitted limits input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ entries a.batches ≤ limits.totalChildren :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.bounds h

/-- Bind the original indexed frame to its native cut, charged entry count
and complete key and value storage, including masked words. -/
theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {i size : Nat} {block : Arrow.FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.rows.length = l.parent.length ∧ x.entryCount = l.entries.length ∧
      4 * x.entryCount ≤ (Arrow.Body.sliceBuffer body l.keyData).len ∧
      4 * x.entryCount ≤ (Arrow.Body.sliceBuffer body l.valueData).len ∧
      RowsAt l body x.rows :=
  Proofs.Formats.Feather.Lattice.Lossless.MapInt32.physical w h pos fr sz

end Silmaril.Formats.Feather.Lattice.Lossless.MapInt32
