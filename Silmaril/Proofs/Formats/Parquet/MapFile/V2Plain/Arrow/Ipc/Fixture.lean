module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
import Silmaril.Prelude.Bytes.Thms

/-! PyArrow 26.0.1 schema and record metadata at their original offsets.
The two writer bodies differ only in the low octet of the fourth key. -/

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Fixture

open Silmaril.Formats Feather.V1.FlatBuffers Feather.V2 Parquet MapFile.V2Plain ToArrow.Ipc
open Feather.V1 (FBTable)
open Feather.V2.Temporal

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

local notation "schemaMeta₀" =>
  (KBytes.leaf 280
    (0x800080000000c000401000000000a000800050006000c000a000000000010 +
    0x1411010000ffffffa40000000400000001000000040000000800040000 * 2^256 +
    0xffffff8cffffffd00000006d0000000100000010000000010000000400000018 * 2^512 +
    0x7000000280000006c000000020000000400000024000000180d000000 * 2^768 +
    0x100000000c0007000600080014001000000004000400040073656972746e65 * 2^1024 +
    0x756c617600000005000000000000000400000018000000100201000000000010 * 2^1280 +
    0x100000000c000700000008001400100000002001000000ffffffc400000065 * 2^1536 +
    0x79656b0000000300000000000000040000001c000000100200000000000010 * 2^1792 +
    0x20010000000000000800070008000c0008 * 2^2048) : KBytes)

local notation "batchMeta₀" =>
  (KBytes.leaf 264
    (0x18000403000000000c000c0008000500060016000c0000000000000014 +
    0x100000008c0000000a00080004000c0018000a00000000000000000058 * 2^256 +
    0x1000000000000000000000007000000000000000000000005 * 2^512 +
    0x2000000000000000180000000000000008 * 2^768 +
    0x14000000000000002000000000000000000000000000000020 * 2^1024 +
    0x14000000000000004000000000000000010000000000000038 * 2^1280 +
    0x5000000000000000100000000000000050000000400000000 * 2^1536 +
    0x5000000000000000000000000000000050000000000000000 * 2^1792 +
    0x3 * 2^2048) : KBytes)

local notation "body₀" =>
  (fun repeated : Bool => KBytes.leaf 88
    (0x50000000400000001000000000000000000000000000000000000001e +
    0x12000000007fffffff80000000000000008000000000000001 * 2^256 +
    0x8000000000000000000000007fffffff00000000 * 2^512 + (ite (repeated = true) 0 (2^352))) : Bool → KBytes)

local notation "input₀" =>
  (fun (repeated eos : Bool) =>
    KBytes.node (ite (eos = true) 656 648)
      (KBytes.node 288 (KBytes.leaf 8 0x118ffffffff) schemaMeta₀)
      (KBytes.node (ite (eos = true) 368 360)
        (KBytes.node 272 (KBytes.leaf 8 0x108ffffffff) batchMeta₀)
        (KBytes.node (ite (eos = true) 96 88) (body₀ repeated)
          (KBytes.leaf (ite (eos = true) 8 0) 0xffffffff))) : Bool → Bool → KBytes)

local notation "noRecords₀" =>
  (KBytes.node 296 (KBytes.node 288 (KBytes.leaf 8 0x118ffffffff) schemaMeta₀) (KBytes.leaf 8 0xffffffff) : KBytes)

local notation "caps₀" =>
  (Caps.mk (Arrow.ListInt32.Stream.Limits.mk (Arrow.Limits.mk 280 88 4 5 1) 5 5) 656 : Caps)

local notation "rows₀" =>
  (fun repeated : Bool =>
    [none, some [], some [(1, none)],
     some [(Int32.minValue, some Int32.maxValue), (0, none), (ite (repeated = true) Int32.minValue (-2147483647), none)],
     some [(Int32.maxValue, some Int32.minValue)]] : Bool → List Row)

local notation "batch₀" =>
  (fun repeated : Bool => MapInt32.Batch.mk (field "m") 288 264 88 5 (rows₀ repeated) : Bool → MapInt32.Batch)

private def layout : MapInt32.Layout :=
  ⟨⟨5, 1⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 3⟩,
    ⟨0, 1⟩, ⟨8, 24⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨32, 20⟩, ⟨56, 1⟩, ⟨64, 20⟩⟩

private theorem jump {s : KBytes} {p q : Nat}
    (h : s.readLE p 4 = some (q - p) ∧ p + 4 ≤ q ∧ q - p < 2^31 ∧ q < s.len) : UOffset s p q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem table {s : KBytes} {t : FBTable} (w : Nat)
    (h : (4 ≤ t.start ∧ t.start % 4 = 0) ∧
      (s.readLE t.start 4 = some w ∧ w ≠ 0 ∧ (t.vtable : Int) = t.start - signedValue 4 w) ∧
      (4 ≤ t.vtable ∧ t.vtable % 2 = 0) ∧ s.readLE t.vtable 2 = some (4 + 2 * t.slots) ∧
      t.vtable + (4 + 2 * t.slots) ≤ s.len ∧ s.readLE (t.vtable + 2) 2 = some (t.stop - t.start) ∧
      (t.start + 4 ≤ t.stop ∧ t.stop ≤ s.len) ∧
      (t.vtable + (4 + 2 * t.slots) ≤ t.start ∨ t.stop ≤ t.vtable)) : TableAt s t := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  exact ⟨a, ⟨w, b⟩, c, d, e, f, g, i⟩

private theorem absent {s : KBytes} {t : FBTable} {j w : Nat}
    (h : t.slots ≤ j ∨ (j < t.slots ∧ s.readLE (t.vtable + 4 + j * 2) 2 = some 0)) :
    SlotAt s t j w none :=
  .absent (h.imp_left fun le => ⟨le, rfl⟩)

private theorem stored {s : KBytes} {t : FBTable} {j w : Nat} (n : Nat)
    (h : (j < t.slots ∧ s.readLE (t.vtable + 4 + j * 2) 2 = some n) ∧
      4 ≤ n ∧ (t.start + n) % w = 0 ∧ t.start + n + w ≤ t.stop) :
    SlotAt s t j w (some (t.start + n)) :=
  .present (.inr h.1) h.2.1 h.2.2.1 h.2.2.2

private theorem scalar {s : KBytes} {t : FBTable} {j w n : Nat} (delta : Nat)
    (h : SlotAt s t j w (some (t.start + delta))) (word : s.read (t.start + delta) w = n) :
    ScalarField s t j w n := word ▸ .stored h

private theorem empty {s : KBytes} {t : FBTable} {j w : Nat} (h : SlotAt s t j 4 none) :
    Metadata.EmptyVector s t j w := ⟨0, .absent (.absent h)⟩

private def schemaMessage : Metadata.MessageAt (caps₀).record.ipc schemaMeta₀ 1 0 :=
  ⟨⟨16, 28, 6, 3⟩, ⟨36, 44, 28, 2⟩,
    ⟨rfl, by decide, jump (by decide), table 10 (by decide), by decide,
      scalar 6 (stored 6 (by decide)) (by decide), empty (absent (by decide))⟩,
    scalar 5 (stored 5 (by decide)) (by decide), .present (stored 8 (by decide)) (jump (by decide)), table 8 (by decide),
    .default (absent (by decide)), by decide⟩

private def mField : MapInt32.BranchAt schemaMeta₀ 48 17 true 1 "m" :=
  ⟨⟨52, 72, 144, 6⟩, ⟨88, 92, 136, 0⟩, some "m",
    jump (by decide), table 4294967204 (by decide), by decide,
    .present (pos := 80) _ (.present (stored 8 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel), rfl,
    scalar 6 (stored 6 (by decide)) (by decide), scalar 7 (stored 7 (by decide)) (by decide),
    .present (stored 12 (by decide)) (jump (by decide)), table 4294967248 (by decide),
    (absent (by decide)), 76,
    ⟨.present (position := 72) (.present (stored 16 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide), by decide⟩,
    empty (absent (by decide))⟩

private def entriesField : MapInt32.BranchAt schemaMeta₀ 76 13 false 2 "entries" :=
  ⟨⟨92, 112, 208, 6⟩, ⟨140, 144, 136, 0⟩, some "entries",
    jump (by decide), table 4294967180 (by decide), by decide,
    .present (pos := 124) _ (.present (stored 8 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel), rfl,
    .default (absent (by decide)), scalar 7 (stored 7 (by decide)) (by decide),
    .present (stored 12 (by decide)) (jump (by decide)), table 4 (by decide),
    (absent (by decide)), 116,
    ⟨.present (position := 112) (.present (stored 16 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide), by decide⟩,
    empty (absent (by decide))⟩

private def keyField : Metadata.FieldAt schemaMeta₀ 116 ⟨"key", false, .primitive .int32⟩ :=
  ⟨⟨224, 244, 208, 6⟩, ⟨264, 276, 256, 2⟩, 2, some "key",
    jump (by decide), table 16 (by decide), by decide,
    .present (pos := 248) _ (.present (stored 8 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel), rfl,
    .default (absent (by decide)), scalar 7 (stored 7 (by decide)) (by decide),
    .present (stored 12 (by decide)) (jump (by decide)), table 8 (by decide),
    .int32 (by decide) (scalar 8 (stored 8 (by decide)) (by decide)) (scalar 7 (stored 7 (by decide)) (by decide)),
    (absent (by decide)), ⟨248, .present (position := 244) (.present (stored 16 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide)⟩,
    empty (absent (by decide))⟩

private def valueField : Metadata.FieldAt schemaMeta₀ 120 ⟨"value", true, .primitive .int32⟩ :=
  ⟨⟨160, 180, 144, 6⟩, ⟨196, 208, 256, 2⟩, 2, some "value",
    jump (by decide), table 16 (by decide), by decide,
    .present (pos := 184) _ (.present (stored 8 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel), rfl,
    scalar 6 (stored 6 (by decide)) (by decide), scalar 7 (stored 7 (by decide)) (by decide),
    .present (stored 12 (by decide)) (jump (by decide)), table 4294967236 (by decide),
    .int32 (by decide) (scalar 8 (stored 8 (by decide)) (by decide)) (scalar 7 (stored 7 (by decide)) (by decide)),
    (absent (by decide)), ⟨184, .present (position := 180) (.present (stored 16 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide)⟩,
    empty (absent (by decide))⟩

private theorem schemaBytes : MapInt32.SchemaBytes (caps₀).record.ipc schemaMeta₀ (field "m") :=
  ⟨schemaMessage, ⟨⟨48, by decide, .default (absent (by decide)),
    ⟨.present (position := 44) (.present (stored 4 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide), by decide⟩,
    by decide, empty (absent (by decide)), empty (absent (by decide)),
    ⟨mField, by decide, .default (absent (by decide)), entriesField, by decide, keyField, valueField⟩⟩⟩⟩

private def batchMessage : Metadata.MessageAt (caps₀).record.ipc batchMeta₀ 3 88 :=
  ⟨⟨20, 42, 8, 4⟩, ⟨52, 76, 42, 3⟩,
    ⟨rfl, by decide, jump (by decide), table 12 (by decide), by decide,
      scalar 6 (stored 6 (by decide)) (by decide), empty (absent (by decide))⟩,
    scalar 5 (stored 5 (by decide)) (by decide), .present (stored 8 (by decide)) (jump (by decide)), table 10 (by decide),
    scalar 12 (stored 12 (by decide)) (by decide), by decide⟩

private def recordBytes : Metadata.BatchAt (caps₀).record.ipc batchMeta₀ (MapInt32.record layout) 88 := by
  refine ⟨batchMessage, by decide, scalar 12 (stored 12 (by decide)) (by decide), by decide, by decide, 200, 80,
    ⟨.present (position := 196) (.present (stored 4 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide), by decide⟩,
    ⟨.present (position := 76) (.present (stored 8 (by decide)) (jump (by decide)))
      (by decide) (by decide) (by decide), by decide⟩,
    by decide, by decide, absent (by decide), empty (absent (by decide)), ?_, ?_⟩
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
    all_goals unfold Metadata.LongAt; decide
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
    all_goals unfold Metadata.LongAt; decide

private def pairs (repeated : Bool) : List Entry :=
  [(1, none), (Int32.minValue, some Int32.maxValue), (0, none),
    (if repeated then Int32.minValue else -2147483647, none), (Int32.maxValue, some Int32.minValue)]

private theorem rowsAt (repeated : Bool) : MapInt32.RowsAt layout (body₀ repeated) (rows₀ repeated) := by
  refine ⟨?_, rfl, pairs repeated, rfl, ?_, ?_⟩
  · cases repeated <;> decide +kernel
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
    · refine ⟨?_, ⟨true, ?_, 1, ?_, ?_⟩,
        ⟨false, ?_, 0, ?_, ?_⟩⟩
      all_goals cases repeated <;> rfl
    · refine ⟨?_, ⟨true, ?_, 2147483648, ?_, ?_⟩,
        ⟨true, ?_, 2147483647, ?_, ?_⟩⟩
      all_goals cases repeated <;> rfl
    · refine ⟨?_, ⟨true, ?_, 0, ?_, ?_⟩,
        ⟨false, ?_, 0, ?_, ?_⟩⟩
      all_goals cases repeated <;> rfl
    · refine ⟨?_, ⟨true, ?_, (if repeated then 2147483648 else 2147483649), ?_, ?_⟩,
        ⟨false, ?_, 0, ?_, ?_⟩⟩
      all_goals cases repeated <;> rfl
    · refine ⟨?_, ⟨true, ?_, 2147483647, ?_, ?_⟩,
        ⟨true, ?_, 2147483648, ?_, ?_⟩⟩
      all_goals cases repeated <;> rfl
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
    · refine ⟨false, 0, 0, ?_, ?_, ?_, by decide, by decide, by change 0 ≤ 5; decide, rfl⟩
      all_goals cases repeated <;> rfl
    · refine ⟨true, 0, 0, ?_, ?_, ?_, by decide, by decide, by change 0 ≤ 5; decide, rfl⟩
      all_goals cases repeated <;> rfl
    · refine ⟨true, 0, 1, ?_, ?_, ?_, by decide, by decide, by change 1 ≤ 5; decide, rfl⟩
      all_goals cases repeated <;> rfl
    · refine ⟨true, 1, 4, ?_, ?_, ?_, by decide, by decide, by change 4 ≤ 5; decide, rfl⟩
      all_goals cases repeated <;> rfl
    · refine ⟨true, 4, 5, ?_, ?_, ?_, by decide, by decide, by change 5 ≤ 5; decide, rfl⟩
      all_goals cases repeated <;> rfl

private theorem envelope {s : KBytes} {pos size : Nat} (wf : s.wf = true)
    (aligned : pos % 8 = 0) (inside : pos + 8 + size ≤ s.len)
    (marker : s.read pos 4 = 0xffffffff) (word : s.read (pos + 4) 4 = size)
    (range_ : 0 < size ∧ size < 2^31 ∧ size % 8 = 0 ∧ size ≤ (caps₀).record.ipc.metadataBytes) :
    Arrow.EnvelopeWire (caps₀).record.ipc s.toList pos (.metadata size) := by
  unfold Arrow.EnvelopeWire
  dsimp only
  rw [KBytes.length_toList s wf, ← KBytes.read_eq s pos 4 wf (by omega),
    ← KBytes.read_eq s (pos + 4) 4 wf (by omega)]
  exact ⟨aligned, by omega, marker, word, range_.1, range_.2.1, range_.2.2.1, range_.2.2.2, inside⟩

private theorem marker {s : KBytes} {pos : Nat} (wf : s.wf = true) (aligned : pos % 8 = 0)
    (inside : pos + 8 = s.len) (magic : s.read pos 4 = 0xffffffff) (zero : s.read (pos + 4) 4 = 0) :
    Arrow.EnvelopeWire (caps₀).record.ipc s.toList pos .eos := by
  unfold Arrow.EnvelopeWire
  dsimp only
  rw [KBytes.length_toList s wf, ← KBytes.read_eq s pos 4 wf (by omega),
    ← KBytes.read_eq s (pos + 4) 4 wf (by omega)]
  exact ⟨aligned, inside.le, magic, zero⟩

public theorem recordsPrefix (repeated eos : Bool) :
    Prefix caps₀ (input₀ repeated eos) "m" 280 648 [batch₀ repeated] := by
  have wf : (input₀ repeated eos).wf = true := by cases eos <;> rfl
  have sch : (input₀ repeated eos).slice 8 280 = schemaMeta₀ := by rfl
  have atBatch : (input₀ repeated eos).slice 296 264 = batchMeta₀ := by rfl
  have payload : (input₀ repeated eos).slice 560 88 = body₀ repeated := by cases repeated <;> rfl
  have env : Arrow.EnvelopeWire (caps₀).record.ipc (input₀ repeated eos).toList 0 (.metadata 280) := by
    exact envelope wf rfl (by cases eos <;> cases repeated <;> decide) rfl rfl (by decide)
  have recordEnv : Arrow.EnvelopeWire (caps₀).record.ipc (input₀ repeated eos).toList 288 (.metadata 264) := by
    exact envelope wf rfl (by cases eos <;> cases repeated <;> decide) rfl rfl (by decide)
  have frame : MapInt32.FrameAt (caps₀).record (input₀ repeated eos) 288 264 88 layout :=
    ⟨wf, recordEnv, by rw [atBatch]; exact recordBytes, by decide, by decide, by decide,
      by cases eos <;> cases repeated <;> decide⟩
  have record : Record caps₀ (input₀ repeated eos) "m" 288 (batch₀ repeated) :=
    ⟨rfl, rfl, layout, ⟨frame⟩, payload.symm ▸ rowsAt repeated, rfl⟩
  exact ⟨⟨wf, by cases eos <;> cases repeated <;> decide, env, by rw [sch]; exact schemaBytes, by decide⟩,
    .cons record (.nil 648), by cases repeated <;> decide, by cases repeated <;> decide, by cases repeated <;> decide⟩

public theorem witness (repeated : Bool) :
    Wire caps₀ (input₀ repeated true) "m" 280 648 [batch₀ repeated] := by
  have h := recordsPrefix repeated true
  exact ⟨h, marker h.header.source rfl rfl rfl rfl, rfl⟩

public theorem emptyStream : Wire caps₀ noRecords₀ "m" 280 288 [] := by
  have head : Header caps₀ noRecords₀ "m" 280 :=
    ⟨rfl, by decide, envelope rfl rfl (by decide) rfl rfl (by decide), schemaBytes, by decide⟩
  exact ⟨⟨head, .nil 288, by decide, by decide, by decide⟩, marker rfl rfl rfl rfl rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Fixture
