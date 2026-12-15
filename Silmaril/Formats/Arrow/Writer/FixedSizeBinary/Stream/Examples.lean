module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Thms
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Examples
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Fixture
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Examples

open Record.Examples (f g columns)

def fields (rev : Bool) := (columns rev).map Record.Column.field

def empty (rev : Bool) := (columns rev).map fun c => {c with slots := []}

def last (rev : Bool) : List Record.Column :=
  let changed := {f with slots := [some (.ofList [42, 255, 1]), none]}
  if rev then [g, changed] else [changed, g]

def batches (rev : Bool) : List Batch :=
  [⟨2, columns rev⟩, ⟨0, empty rev⟩, ⟨2, last rev⟩]

/-- Parts of two unchanged PyArrow 26.0.1 streams, as little-endian words. -/
def schemaWords (rev : Bool) : List Nat :=
  [0xb0ffffffff, 0xa000000000010, 0x800050006000c, 0x401000000000a,
   0x800080000000c, 0x800040000, 0x200000004, 0x1400000050] ++
  if rev then
    [0x6000800140010, 0x100000000c0007, 0xf01000000000010, 0x1400000010,
     4, 0x6600000001, 0x3ffffffca, 0x800140010,
     0x100000000c0007, 0xf00000000000010, 0x1800000010, 4,
     0x6006700000001, 0x600040008, 5]
  else
    [0x800140010, 0x100000000c0007, 0xf00000000000010, 0x1400000010,
     4, 0x6700000001, 0x5ffffffca, 0x6000800140010,
     0x100000000c0007, 0xf01000000000010, 0x1800000010, 4,
     0x6006600000001, 0x600040008, 3]

def emptyWords : List Nat :=
  [0xa0ffffffff, 0xa000000000010, 0x800050006000e, 0x403000000000a,
   0xa000000000010, 0x800040000000c, 0x500000000a, 0x400000004,
   0, 0, 0, 0, 0, 0, 0, 0, 0x200000000, 0, 0, 0, 0]

/-- The two nonempty PyArrow records differ in exactly one present octet. -/
def lastWords (rev : Bool) :=
  (Record.Examples.original rev).set (if rev then 27 else 25) 0x4d586301ff2a

def leading (rev : Bool) :=
  emitWords 8 (schemaWords rev) ++ emitWords 8 (Record.Examples.original rev) ++ emitWords 8 emptyWords

def source (rev : Bool) := leading rev ++ emitWords 8 (lastWords rev) ++ StreamWriter.eos

def originalLimits : Limits :=
  ⟨⟨{Record.Examples.originalLimits with batches := 3}, 4, 8⟩, 808⟩

def observed (rev : Bool) : Trace :=
  ⟨fields rev, 184, [⟨2, columns rev, 408⟩, ⟨0, empty rev, 576⟩, ⟨2, last rev, 800⟩], 800⟩

/-- Both original orders, including the empty middle record and the distinct last value. -/
theorem original_stream (rev : Bool) :
    read originalLimits (source rev) = .ok (observed rev) := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  cases rev <;> rfl

/-- Synthetic one-short aggregate caps on the unchanged forward stream. -/
theorem short_caps :
    let x := source false
    let o := originalLimits.arrow
    read {originalLimits with maxBytes := 807} x = .error .bytes ∧
    read ⟨{o with ipc.batches := 2}, 808⟩ x = .error (.ipc (.limit .batches)) ∧
    read ⟨{o with totalRows := 3}, 808⟩ x = .error (.ipc (.limit .totalRows)) ∧
    read ⟨{o with totalCells := 7}, 808⟩ x = .error (.ipc (.limit .totalCells)) := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Per-message limits are separate from the aggregate caps. -/
theorem message_caps :
    let x := source false
    let o := originalLimits.arrow
    read ⟨{o with ipc.metadataBytes := 183}, 808⟩ x = .error (.ipc (.limit .metadataBytes)) ∧
    read ⟨{o with ipc.bodyBytes := 31}, 808⟩ x = .error (.ipc (.limit .bodyBytes)) := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  exact ⟨rfl, rfl⟩

/-- Synthetic final descriptor of five bytes truncates the inactive width-3
slot. Both earlier records and the final envelope and body extent are intact. -/
theorem later_stride :
    let bad := leading false ++ emitWords 8 ((lastWords false).set 14 5) ++ StreamWriter.eos
    read originalLimits bad = .error (.ipc (.malformed .batchLayout)) := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  rfl

/-- Synthetic missing, partial, corrupt and duplicate end markers. -/
theorem end_markers :
    let x := leading false ++ emitWords 8 (lastWords false)
    read originalLimits x = .error (.ipc (.malformed .truncated)) ∧
    read originalLimits (x ++ KBytes.leaf 4 0xffffffff) = .error (.ipc (.malformed .truncated)) ∧
    read originalLimits (x ++ KBytes.leaf 8 0) = .error (.ipc (.malformed .continuation)) ∧
    read {originalLimits with maxBytes := 816} (source false ++ StreamWriter.eos) =
      .error (.ipc (.malformed .trailingBytes)) := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  exact ⟨rfl, rfl, rfl, rfl⟩

def canonicalLimits : Limits :=
  ⟨⟨{Record.Examples.limits with batches := 3}, 4, 8⟩, 912⟩

theorem both_admitted (rev : Bool) : Admitted canonicalLimits (fields rev) (batches rev) := by
  apply Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Fixture.sample
  · cases rev <;> simp [fields, batches, columns, empty, last]
  all_goals cases rev <;> decide +kernel

theorem canonical_stream (rev : Bool) :
    let input := wire (fields rev) (batches rev)
    emit canonicalLimits (fields rev) (batches rev) = .ok input ∧
      read canonicalLimits input = .ok (expected (fields rev) (batches rev)) :=
  roundtrip (both_admitted rev)

theorem writer_caps :
    let write := fun l => emit l (fields false) (batches false)
    let o := canonicalLimits.arrow
    write {canonicalLimits with maxBytes := 911} = .error .bytes ∧
    write ⟨{o with ipc.batches := 2}, 912⟩ = .error (.ipc (.limit .batches)) ∧
    write ⟨{o with totalRows := 3}, 912⟩ = .error (.ipc (.limit .totalRows)) ∧
    write ⟨{o with totalCells := 7}, 912⟩ = .error (.ipc (.limit .totalCells)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- Synthetic streams with no records, one empty record and two empty records. -/
theorem empty_cuts :
    let head := emitWords 8 (schemaWords false)
    let blank := emitWords 8 emptyWords
    let cuts := fun input => (read originalLimits input).map fun t => t.records.map Record.Result.rows
    cuts (head ++ StreamWriter.eos) = .ok [] ∧
      cuts (head ++ blank ++ StreamWriter.eos) = .ok [0] ∧
      cuts (head ++ blank ++ blank ++ StreamWriter.eos) = .ok [0, 0] := by
  simp only [Stream.read, originalLimits, drain.eq_2, drain.eq_1]
  exact ⟨rfl, rfl, rfl⟩

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Examples
