module

public import Silmaril.Prelude.LayoutRep.Struct.Thms
public import Silmaril.Prelude.LayoutRep.Scalar
public import Silmaril.Prelude.LayoutRep.Blob
public import Silmaril.Prelude.ByteStruct.Derive
meta import Silmaril.Prelude.LayoutRep.Struct.Thms
meta import Silmaril.Prelude.LayoutRep.Scalar
meta import Silmaril.Prelude.LayoutRep.Blob
meta import Silmaril.Prelude.ByteStruct.Derive

/-! # Selected profiles, nested records and an active union payload -/

@[expose] public section
namespace Silmaril.LayoutRep.Examples

open ScalarABI StructLayout

example : IsPacked (Blob.FixedBytes 0) := inferInstance
example : IsPacked Int64 := inferInstance
example : IsPacked (Packed UInt128) := inferInstance
#guard (layoutOf (PlatformLayout Target.i386SysV Int64)).toPair == (8, 4)
#guard (layoutOf (Packed Int64)).toPair == (8, 8)

-- An incomplete declaration can select a profile without inventing storage.
inductive OpaqueHandle
instance : HasPartialLayoutIn Target.i386SysV OpaqueHandle := ⟨.error .opaque⟩

example : partialLayoutOf (PlatformLayout Target.i386SysV OpaqueHandle) = .error .opaque := rfl
example : True := by
  fail_if_success have := inferInstanceAs (HasLayout (PlatformLayout Target.i386SysV OpaqueHandle))
  trivial

@[c_struct]
structure Header where
  tag : UInt8
  stamp : UInt64

def header : Header := ⟨4, 0x1234⟩
def headerFields : Members Header.byteLayout := fun _ => .retainAll _
def on32 := Header.byteLayoutAt Target.i386SysV rfl
def fields32 : Members on32 := fun _ => .retainAll _

instance : HasLayoutRep Header := ⟨headerFields.fixed⟩
instance : HasLayoutRepIn Target.i386SysV Header := ⟨fields32.fixed⟩
instance : Selector (layoutRep Header) := headerFields.selector
instance : Selector (layoutRepIn Target.i386SysV Header) := fields32.selector

theorem header_determined (i : Header.byteLayout.Index) : (headerFields i).Determined := by
  apply FieldMask.determined_of_bytes
  exact Fin.cases (inferInstanceAs (Blob.Bytes UInt8))
    (Fin.cases (inferInstanceAs (Blob.Bytes UInt64)) (fun j => j.elim0)) i

example : (layoutRep Header).Precise := headerFields.precise header_determined

def compactFields : Members Header.byteLayout.packed := fun _ => .retainAll _

theorem compact_unique (s : Header) : Header.byteLayout.packed.UniqueFields s :=
  uniqueFields_of_bytes (L := Header.byteLayout.packed) (Fin.cases (inferInstanceAs (Blob.Bytes UInt8))
    (Fin.cases (inferInstanceAs (Blob.Bytes UInt64)) (fun j => j.elim0))) s

instance : HasPackedLayout Header :=
  ⟨_, compactFields.fixed,
    compactFields.noPadding compact_unique (fun _ => Header.byteLayout.packed_padding ())⟩

instance : Selector (HasPackedLayout.model (T := Header)) := compactFields.selector

example : ¬ IsPacked Header := fun h =>
  (by decide +kernel : layoutOf Header ≠ layoutOf (Packed Header)) h.layout_eq

example : LayoutIso (Packed Header) Header := inferInstance

@[bytestruct]
structure Pair where
  wire : Packed Header
  legacy : PlatformLayout Target.i386SysV Header

#guard Pair.getter.legacy.fixedSpan.start == 12
#guard Pair.layout.width == 24

@[bytestruct packed]
structure Envelope where
  prefixByte : UInt8
  item : Header

def envelopeFields : Members Envelope.layout :=
  Fin.cases (.retainAll _) (Fin.cases (.ofModel _ (layoutRep Header) fun _ _ => Iff.rfl) (fun j => j.elim0))

theorem envelope_determined (i : Envelope.layout.Index) : (envelopeFields i).Determined :=
  Fin.cases (FieldMask.determined_of_bytes _ (inferInstanceAs (Blob.Bytes UInt8)))
    (Fin.cases (fun x _ _ ha hb => headerFields.determined header_determined (x := x.item) ha hb) (fun j => j.elim0)) i

example : envelopeFields.fixed.Precise := envelopeFields.precise envelope_determined

def envelope : Envelope := ⟨1, header⟩

-- Packing the envelope leaves seven bytes of padding inside its header.
example : ¬ envelopeFields.fixed.NoPadding := fun h =>
  (by decide +kernel : envelopeFields.fixed.mask envelope 2 ≠ true) (h.2 envelope 2 (by decide +kernel))

@[bytestruct]
structure Packet where
  payload : ByteArray
  checksum : UInt16

def packetFields : Members Packet.layout := fun _ => .retainAll _
instance : LayoutLike Packet := ⟨schemaGeometry Packet.layout⟩
instance : HasDynamicLayoutRep Packet := ⟨packetFields.model⟩

/-- Four-byte union payload. The caller supplies the active member. -/
inductive Payload where
  | byte (x : UInt8)
  | word (x : UInt32)

def payloadBytes : Payload → ByteArray
  | .byte x => ⟨#[x, 0, 0, 0]⟩
  | .word x => Blob.bytes x

def payloadMask : Payload → Nat → Bool
  | .byte _ => (· == 0)
  | .word _ => fun _ => true

def payload : Fixed Payload (layoutOf UInt32) :=
  .ofMasked _ payloadBytes (by intro x; cases x <;> rfl) payloadMask

example : payload.Precise := Model.ofMasked_precise _ _ (by intro x; cases x <;> rfl) _

-- Inactive storage may contain arbitrary bytes.
example : payload.valid (.byte 7) ⟨#[7, 88, 99, 11]⟩ := by
  refine ⟨rfl, fun i _ h => ?_⟩
  have : i = 0 := eq_of_beq h
  subst i; rfl

example : ¬ payload.valid (.byte 7) ⟨#[8, 88, 99, 11]⟩ := fun h =>
  (by decide : (some 8 : Option UInt8) ≠ some 7) (h.2 0 (by decide) rfl)

def regression : Bool :=
  let host := layoutRep Header
  let alt := layoutRep (PlatformLayout Target.i386SysV Header)
  let nested := envelopeFields.fixed
  let p : Packet := ⟨⟨#[1, 2, 3]⟩, 0x1234⟩
  (layoutOf (Packed Header)).toPair == (9, 1) &&
  (Selector.encode (M := layoutRep (Packed Header)) ⟨header⟩).data == #[4, 0x34, 0x12, 0, 0, 0, 0, 0, 0] &&
  host.padding header 4 && alt.meaningful ⟨header⟩ 4 &&
  (Selector.encode (M := alt) ⟨header⟩).data == #[4, 0, 0, 0, 0x34, 0x12, 0, 0, 0, 0, 0, 0] &&
  (Pair.layout.encode ⟨⟨header⟩, ⟨header⟩⟩).data[16]? == some 0x34 &&
  nested.padding envelope 2 && nested.meaningful envelope 9 &&
  !nested.padding envelope 17 && !nested.meaningful envelope 17 &&
  packetFields.model.padding p 3 && packetFields.model.meaningful p 4 &&
  (packetFields.selector.encode p).data == #[1, 2, 3, 0, 0x34, 0x12] &&
  payload.padding (.byte 7) 3 && payload.meaningful (.word 7) 3

#guard regression

end Silmaril.LayoutRep.Examples
