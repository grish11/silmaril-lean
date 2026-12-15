module

public import Silmaril.Prelude.TypeFamily.Catalogue
public import Silmaril.Wasm.Component.Reference.ABI.Layout.Defs

/-! # Linear-memory and Canonical ABI families -/

@[expose] public section
namespace Silmaril.TypeFamily

open Wasm (AddrType)
open ScalarABI (WasmNumeric WitScalar)

/-- Both memory widths use the same natural numeric slots. -/
instance (p : AddrType) : ABI.Aligned p WasmNumeric :=
  ScalarABI.Storage.aligned p WasmNumeric.storage

def wasmAt (p : AddrType) (k : WasmNumeric) : Entry (ABI.field p k) := wasmNumeric k

def pointerField (p : AddrType) : Layout :=
  let a := Wasm.Component.ABI.pointerAlignment p
  ⟨a.bytes, a.bytes, a.bytes_pos⟩

def addressAt (p : AddrType) : Entry (pointerField p) := .address _

/-- The canonical ABI stores a pointer followed by a length. The latter
can encode a string encoding tag. Neither word validates external memory. -/
structure Descriptor (p : AddrType) where
  ptr : Entry.Address (pointerField p).size
  len : ByteVec (pointerField p).size

def componentField (l : Wasm.Component.ABI.Layout) : Layout :=
  ⟨l.size, l.alignment.bytes, l.alignment.bytes_pos⟩

/-- The two-word header shared by strings and dynamic lists. -/
def descriptorAt (p : AddrType) : Entry (componentField (Wasm.Component.ABI.pointerLayout p)) :=
  Entry.ofWord _ (Descriptor p) fun x =>
    ByteVec.castWidth (by cases p <;> rfl) (ByteVec.join x.ptr.bits x.len)

theorem descriptor_list_layout {R : Type _} (p : AddrType)
    (elem : Wasm.Component.WIT.ClosedType R) :
    (descriptorAt p).fixed.layout = componentField (Wasm.Component.ABI.layout p (.list elem)) := by
  rw [Wasm.Component.ABI.layout]
  rfl

instance (p : AddrType) : ABI.Aligned p Wasm.Component.WIT.Primitive where
  size k := (Wasm.Component.ABI.primitiveLayout p k).size
  alignment k := (Wasm.Component.ABI.primitiveLayout p k).alignment.bytes
  positive k := (Wasm.Component.ABI.primitiveLayout p k).alignment.bytes_pos

def witAt (p : AddrType) : (k : Wasm.Component.WIT.Primitive) → Entry (ABI.field p k)
  | .string => descriptorAt p
  | .bool => .boolean
  | .char => .character
  | _ => .raw _

/-- Embed the fixed Prelude vocabulary into the component grammar. -/
def primitive : WitScalar → Wasm.Component.WIT.Primitive
  | .bool => .bool | .char => .char
  | .s8 => .s8 | .u8 => .u8 | .s16 => .s16 | .u16 => .u16
  | .s32 => .s32 | .u32 => .u32 | .s64 => .s64 | .u64 => .u64
  | .f32 => .f32 | .f64 => .f64

theorem wit_scalar_field (p : AddrType) (k : WitScalar) :
    ABI.field p (primitive k) = ABI.field ScalarABI.WitABI.canonical k := by cases k <;> rfl

theorem wit_scalar_entry (p : AddrType) (k : WitScalar) :
    HEq (witAt p (primitive k)) (witScalar k) := by cases k <;> rfl

instance (priority := low) (p q : AddrType) (k : WasmNumeric) :
    Entry.Paired (wasmAt p) k q := ⟨wasmAt q k, rfl⟩

/-- Fixed WIT scalars cross memory widths. String headers keep their pointer width. -/
abbrev portableWit : Wasm.Component.WIT.Primitive → Bool
  | .string => false
  | _ => true

instance (k : WitScalar) : Entry.Portable (portableWit (primitive k)) :=
  ⟨by cases k <;> rfl⟩

instance (priority := low) (p q : AddrType) (k : Wasm.Component.WIT.Primitive)
    [h : Entry.Portable (portableWit k)] : Entry.Paired (witAt p) k q :=
  ⟨witAt q k, by have ok := h.supported; cases k <;> first | rfl | contradiction⟩

end Silmaril.TypeFamily
