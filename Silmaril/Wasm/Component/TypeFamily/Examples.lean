module

public import Silmaril.Wasm.Component.TypeFamily.Defs
meta import Silmaril.Wasm.Component.TypeFamily.Defs

/-! # A memory64 header with an offset beyond the memory32 range -/

@[expose] public section
namespace Silmaril.TypeFamily.Examples

def strings := Entry.family (witAt .i64)

def slice : strings.code .string :=
  (⟨⟨ByteVec.ofNatWrap 8 0x100000080⟩, ByteVec.ofNatWrap 8 3⟩ : Descriptor .i64)

#guard ((witAt .i64 .string).select.encode slice).data ==
  #[0x80, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]
#guard (witAt .i32 .string).fixed.layout.toPair == (8, 4)
#guard (witAt .i64 .string).fixed.layout.toPair == (16, 8)
#guard (addressAt .i64).fixed.layout.toPair == (8, 8)
#guard (wasmAt .i32 .i64).fixed.layout.toPair == (8, 8)

example (p : Wasm.AddrType) (x : Descriptor p) :
    (flatten (witAt p .string).select x).out.size =
      (Wasm.Component.ABI.pointerLayout p).size :=
  flatten_size (witAt p .string).select x

end Silmaril.TypeFamily.Examples
