module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Fixture

@[expose] public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Examples

def f : Column := ⟨⟨"f", true, 3⟩, [some (.ofList [0,255,1]), none]⟩
def g : Column := ⟨⟨"g", false, 5⟩, [some (.ofList [128,1,2,3,4]), some (.ofList [5,6,7,8,255])]⟩

def columns (reverse : Bool) : List Column := if reverse then [g, f] else [f, g]

def limits : Limits := { fields := 2, rows := 2, metadataBytes := 200, bodyBytes := 40 }

/-- Both orders at the exact canonical metadata and padded body caps. -/
theorem canonical_pair (reverse : Bool) :
    let cs := columns reverse
    emitRecord limits (cs.map Column.field) 2 cs = .ok (canonical 2 cs) ∧
      readRecord limits (cs.map Column.field) (canonical 2 cs) 0 = .ok ⟨2, cs, 248⟩ := by
  apply Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Fixture.two_fields _ 2 40 (by decide) (by decide)
  all_goals cases reverse <;> decide +kernel

/-- Two nodes and four descriptors remain even with a zero-byte body. -/
theorem empty_pair :
    let cs := [{f with slots := []}, {g with slots := []}]
    let l := {limits with bodyBytes := 0}
    emitRecord l (cs.map Column.field) 0 cs = .ok (canonical 0 cs) ∧
      readRecord l (cs.map Column.field) (canonical 0 cs) 0 = .ok ⟨0, cs, 208⟩ := by
  apply Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Fixture.two_fields _ 0 0 (by decide) (by decide)
  all_goals decide +kernel

/-- Unchanged PyArrow 26.0.1 record frames, in little-endian eight-byte words.
The required bitmap is omitted. The masked slot contains 99, 88, 77. -/
def original (reverse : Bool) : List Nat :=
  [0xb8ffffffff, 0x14, 0x500060016000c, 0xc000c0008,
   0x1800040300, 0x20, 0xc0018000a0000, 0xa00080004,
   0x100000005c, 2, 0x400000000, 0] ++
  if reverse then
    [0, 0, 10, 16, 1, 24, 6, 0x200000000, 2, 0, 2, 1,
     0x706050403020180, 0xff08, 1, 0x4d586301ff00]
  else
    [1, 8, 6, 16, 0, 16, 10, 0x200000000, 2, 1, 2, 0,
     1, 0x4d586301ff00, 0x706050403020180, 0xff08]

def originalLimits : Limits := { limits with metadataBytes := 184, bodyBytes := 32 }

theorem original_pair (reverse : Bool) :
    let cs := columns reverse
    readRecord originalLimits (cs.map Column.field) (emitWords 8 (original reverse)) 0 =
      .ok ⟨2, cs, 224⟩ := by cases reverse <;> rfl

/-- Synthetic derivatives of the forward record, replacing one original 64-bit word. -/
def changed (index value : Nat) :=
  readRecord originalLimits [f.field, g.field] (emitWords 8 ((original false).set index value)) 0

/-- Wrong node length and null count, missing descriptor and missing node. -/
theorem counts :
    changed 20 1 = .error (.malformed .batchLayout) ∧
      changed 21 0 = .error (.malformed .batchLayout) ∧
      changed 10 0x300000000 = .error (.malformed .batchLayout) ∧
      changed 19 0x100000000 = .error (.malformed .batchLayout) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A five-byte descriptor truncates the second (masked) width-3 slot.
The other controls alias the bitmap or break the continuation marker. -/
theorem malformed :
    changed 14 5 = .error (.malformed .batchLayout) ∧
      changed 13 0 = .error (.malformed .batchLayout) ∧
      changed 0 0xb800000000 = .error (.malformed .continuation) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Synthetic declarations cannot reinterpret the same original buffers. -/
theorem wrong_fields :
    let b := emitWords 8 (original false)
    readRecord originalLimits [{f.field with width := 0}, g.field] b 0 = .error (.malformed .batchLayout) ∧
      readRecord originalLimits [g.field, f.field] b 0 = .error (.malformed .batchLayout) ∧
      readRecord originalLimits [{f.field with nullable := false}, g.field] b 0 =
        .error (.malformed .batchLayout) := by exact ⟨rfl, rfl, rfl⟩

theorem short_caps :
    let fs := [f.field, g.field]
    let b := emitWords 8 (original false)
    readRecord {originalLimits with metadataBytes := 183} fs b 0 = .error (.limit .metadataBytes) ∧
      readRecord {originalLimits with bodyBytes := 31} fs b 0 = .error (.limit .bodyBytes) ∧
      emitRecord {limits with metadataBytes := 199} fs 2 [f, g] = .error (.limit .metadataBytes) ∧
      emitRecord {limits with bodyBytes := 39} fs 2 [f, g] = .error (.limit .bodyBytes) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [emitRecord, List.map_cons, List.map_nil, ne_eq, not_true_eq_false, false_or]
  rfl

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Examples
