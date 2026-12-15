module

public import Silmaril.Wasm.Component.TypeFamily.Defs
meta import Silmaril.Wasm.Component.TypeFamily.Defs

/-! # A memory64 header with an offset beyond the memory32 range -/

@[expose] public section
namespace Silmaril.TypeFamily.Examples

def strings := Entry.payloads (witAt .i64)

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

abbrev headers := Entry.family (witAt .i64)
def header : headers.Value := ⟨.string, ⟨slice⟩⟩

example : flattenDynamic header = flatten (witAt .i64 .string).select slice := rfl
example : (headers.fixed .string).layout.size = 16 := rfl
example : (headers.fixedIn Wasm.AddrType.i64 .string).layout.size = 16 := rfl
example : LayoutRep.Selector (headers.fixedIn Wasm.AddrType.i32 .char).model := inferInstance
example (p q : Wasm.AddrType) (k : ScalarABI.WitScalar) :
    LayoutRep.Selector ((Entry.family (witAt p)).fixedIn q (primitive k)).model := inferInstance

example (p q : Wasm.AddrType) (k : ScalarABI.WasmNumeric) :
    LayoutRep.Selector ((Entry.family (wasmAt p)).fixedIn q k).model := inferInstance
example (p q : Wasm.AddrType) :
    LayoutRep.Selector ((Entry.family (wasmAt p)).lift
      (fun k => ((Entry.family (wasmAt p)).fixedIn q k).dynamic)).model := inferInstance

example (p : Wasm.AddrType) (x : (Entry.family (wasmAt p)).Value) :
    (flattenDynamic x).out.size = (ABI.field p x.fst).size :=
  flatten_size _ x

example : True := by
  fail_if_success have _ : HasLayoutIn Wasm.AddrType.i32 (headers.El .string) := inferInstance
  trivial

end Silmaril.TypeFamily.Examples
