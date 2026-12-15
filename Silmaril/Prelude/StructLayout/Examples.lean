module

import Silmaril.Prelude.StructLayout.Thms
import Silmaril.Prelude.StructLayout.Morphisms.Thms
import Silmaril.Prelude.Blob.Length.Defs
meta import Silmaril.Prelude.StructLayout.Thms

/-! # Executable consumers of the typed layout builder -/

namespace Silmaril.StructLayout.Examples

structure Header where
  kind : UInt8
  count : UInt16
  flags : UInt8

def profile : ABI.LayoutFn Nat := ⟨fun n => (n, 2), fun _ => by simp⟩

def Header.layout : Static Header where
  fields := [Field.fixed "kind" Header.kind, Field.abi "count" Header.count profile 2 rfl,
    Field.fixed "flags" Header.flags]

def count : Getter Header.layout Header.count := Header.layout.getter ⟨1, by decide⟩

instance : Blob.Image Header := Header.layout.fullImage
instance : Blob.Sized Header := Header.layout.fullSized
instance : Representative Header := Header.layout.representative
instance : StaticStruct Header := Header.layout.fullStruct

example (s : Header) (b : ByteArray) (h : Blob.IsImage s (Blob.ofBytes b)) :
    Blob.segment? count.fixedSpan b = some (Blob.bytes s.count) :=
  count.segment_bytes (StaticStruct.valid h)

example : OffsetSet.Partition (Header.layout.plan.filledSet true id) 0 Header.layout.width :=
  Header.layout.plan.filledSet_partition true id

def sample : Header := ⟨1, 513, 3⟩
def fill (g : Span) : ByteArray := ⟨Array.replicate g.length 255⟩
def other := Header.layout.repad sample (Header.layout.encode sample) fill

theorem other_valid : Blob.IsImage sample (Blob.ofBytes other) :=
  (Header.layout.repad_spec (Header.layout.encode_valid sample) fill
    (fun _ _ => by simp [fill, ByteArray.size])).1

#guard Header.layout.width == 6 && Header.layout.alignment == 2
#guard Header.layout.plan.padding true == [⟨1, 1⟩, ⟨5, 1⟩]
#guard (Header.layout.encode sample).data == #[1, 0, 1, 2, 3, 0]
#guard other.data == #[1, 255, 1, 2, 3, 255]
#guard (Header.layout.packed.encode sample).data == #[1, 1, 2, 3]

example : FinBlob 4 := by
  letI : Blob.HasWidth (Canonical Header.layout.packed) 4 := ⟨by decide +kernel⟩
  exact (Canonical.mk (L := Header.layout.packed) sample : FinBlob 4)
example : True := by
  fail_if_success have : BlobLike Header := inferInstance
  fail_if_success have : Blob.Bytes (Full Header.layout) := inferInstance
  trivial

-- Even a gapless outer layout admits the inner nonzero padding.
def outer : Static Header := { fields := [Field.fixed "inner" id] }
def inner : Getter outer id := outer.getter ⟨0, by decide⟩

example : ∃ b, outer.Valid sample b ∧ Blob.segment inner.fixedSpan b (Blob.ofBytes other) :=
  (inner.image_iff sample _).mp other_valid

structure Packet where
  payload : ByteArray
  trailer : UInt16

def packet : Dynamic Packet where
  fields := [Field.dynamic "bytes" Packet.payload, Field.dynamic "trailer" Packet.trailer 2]

instance : Blob.Image Packet := packet.fullImage
instance : Blob.DynSized Packet := packet.fullDynSized
instance : Representative Packet := packet.representative
instance : DynamicStruct Packet := packet.fullDynamicStruct

def trailer : Getter packet Packet.trailer := packet.getter ⟨1, by decide⟩

example (s : Packet) (b : ByteArray) (h : Blob.IsImage s (Blob.ofBytes b)) :
    Blob.segment? (trailer.span s) b = some (Blob.bytes s.trailer) :=
  trailer.segment_bytes (DynamicStruct.valid h)

#guard (packet.planFor ⟨.empty, 7⟩).spans == [⟨0, 0⟩, ⟨0, 2⟩]
#guard (trailer.span ⟨⟨#[1, 2, 3]⟩, 7⟩).start == 4
#guard (packet.encode ⟨⟨#[1, 2, 3]⟩, 7⟩).data == #[1, 2, 3, 0, 7, 0]
#guard (({ fields := [] } : Static Unit).encode ()).isEmpty

-- A small local reader, independent of a default scalar decoder policy.
def slot : Static UInt8 := { fields := [Field.fixed "x" id 4] }
def first : slot.Index := ⟨0, by decide⟩

def reader : Reader slot where
  decoder := Fin.cases ⟨fun b => b.data[0]?, fun _ => rfl⟩ (fun i => Fin.elim0 i)
  build? f := f first
  roundtrip _ := rfl

example (x : UInt8) : reader.decode? () (slot.encode x) = some x :=
  reader.decode_encode rfl

#guard reader.decode? () ⟨#[42, 99, 98, 97]⟩ == some 42
#guard reader.decode? () ⟨#[42]⟩ == none

-- Promote a gapless full interpretation, with evidence about its only field.
structure Tag where
  code : UInt8

def tag : Static Tag := { fields := [Field.fixed "code" Tag.code] }

theorem uniqueTag (s : Tag) : tag.UniqueFields s := by
  intro i a h
  have : i = (⟨0, by decide⟩ : tag.Index) := Fin.eq_zero i
  subst i
  exact (Blob.Bytes.spec s.code).only h

instance : Blob.Image Tag := tag.fullImage
instance : PackedStruct Tag := tag.fullPackedStruct uniqueTag (by decide +kernel)

example (s : Tag) : Blob.toBlob s = Blob.ofBytes (tag.encode s) := PackedStruct.encode_eq s
example : Blob.width Tag = 1 := by decide +kernel

end Silmaril.StructLayout.Examples
