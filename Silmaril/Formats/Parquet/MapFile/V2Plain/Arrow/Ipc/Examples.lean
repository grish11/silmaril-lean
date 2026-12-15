module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Fixture

/-! PyArrow 26.0.1 uncompressed Map streams. Each literal stores up
to 32 octets in little-endian order. Only eos=false is a synthetic cut. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Examples

open Feather.V2
set_option exponentiation.threshold 4096

def schemaMeta : KBytes :=
  KBytes.leaf 280
    (0x800080000000c000401000000000a000800050006000c000a000000000010 +
    0x1411010000ffffffa40000000400000001000000040000000800040000 * 2^256 +
    0xffffff8cffffffd00000006d0000000100000010000000010000000400000018 * 2^512 +
    0x7000000280000006c000000020000000400000024000000180d000000 * 2^768 +
    0x100000000c0007000600080014001000000004000400040073656972746e65 * 2^1024 +
    0x756c617600000005000000000000000400000018000000100201000000000010 * 2^1280 +
    0x100000000c000700000008001400100000002001000000ffffffc400000065 * 2^1536 +
    0x79656b0000000300000000000000040000001c000000100200000000000010 * 2^1792 +
    0x20010000000000000800070008000c0008 * 2^2048)

def batchMeta : KBytes :=
  KBytes.leaf 264
    (0x18000403000000000c000c0008000500060016000c0000000000000014 +
    0x100000008c0000000a00080004000c0018000a00000000000000000058 * 2^256 +
    0x1000000000000000000000007000000000000000000000005 * 2^512 +
    0x2000000000000000180000000000000008 * 2^768 +
    0x14000000000000002000000000000000000000000000000020 * 2^1024 +
    0x14000000000000004000000000000000010000000000000038 * 2^1280 +
    0x5000000000000000100000000000000050000000400000000 * 2^1536 +
    0x5000000000000000000000000000000050000000000000000 * 2^1792 +
    0x3 * 2^2048)

def body : Bool → KBytes :=
  fun repeated : Bool => KBytes.leaf 88
    (0x50000000400000001000000000000000000000000000000000000001e +
    0x12000000007fffffff80000000000000008000000000000001 * 2^256 +
    0x8000000000000000000000007fffffff00000000 * 2^512 + (if repeated then 0 else 2^352))

def input : Bool → Bool → KBytes :=
  fun (repeated eos : Bool) =>
    KBytes.node (if eos then 656 else 648)
      (.node 288 (.leaf 8 0x118ffffffff) schemaMeta)
      (.node (if eos then 368 else 360)
        (.node 272 (.leaf 8 0x108ffffffff) batchMeta)
        (.node (if eos then 96 else 88) (body repeated) (.leaf (if eos then 8 else 0) 0xffffffff)))

def noRecords : KBytes :=
  KBytes.node 296 (KBytes.node 288 (KBytes.leaf 8 0x118ffffffff) schemaMeta) (KBytes.leaf 8 0xffffffff)

def caps : Caps :=
  ⟨⟨⟨280, 88, 4, 5, 1⟩, 5, 5⟩, 656⟩

def rows : Bool → List Row :=
  fun repeated : Bool =>
    [none, some [], some [(1, none)],
     some [(Int32.minValue, some Int32.maxValue), (0, none), (if repeated then Int32.minValue else -2147483647, none)],
     some [(Int32.maxValue, some Int32.minValue)]]

def batch : Bool → MapInt32.Batch :=
  fun repeated : Bool => ⟨field "m", 288, 264, 88, 5, rows repeated⟩

theorem witness (repeated : Bool) : Wire caps (input repeated true) "m" 280 648 [batch repeated] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Fixture.witness repeated

theorem uniqueKeys : Admitted [rows false] := by decide +kernel

theorem original :
    read caps (input false true) = .ok ⟨"m", [rows false], uniqueKeys⟩ ∧
      Exact (Logical.events ⟨"m", [rows false], uniqueKeys⟩) "m" [rows false] uniqueKeys :=
  admitted (witness false) uniqueKeys

theorem repeated_key : read caps (input true true) = .error .duplicate :=
  duplicate (witness true) (by decide +kernel)

theorem absent : read caps noRecords = .ok ⟨"m", [], by decide⟩ :=
  (admitted Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Fixture.emptyStream (by decide)).1

/-- Synthetic missing EOS takes precedence even after a duplicate. -/
theorem missing_eos (repeated : Bool) :
    read caps (input repeated false) = .error (.record 1 648 (.envelope (.malformed .truncated))) :=
  truncated (Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Fixture.recordsPrefix repeated false) rfl
    (show 648 < 648 + 8 by decide)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Examples
