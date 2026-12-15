module

public import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.StructLayout.Morphisms.Thms
import Silmaril.Prelude.LayoutTree.Traversal.Defs
meta import Silmaril.Prelude.LayoutTree.Traversal.Defs
meta import Silmaril.Prelude.ByteStruct.Derive

/-! Executable declarations and field projection laws. -/

@[expose] public section

namespace Silmaril.ByteStruct.Examples

open StructLayout ScalarABI

@[bytestruct]
structure Header where
  version : UInt8
  count : UInt32
  flags : UInt8

def header : Header := ⟨1, 0x12345678, 2⟩

example : StaticStruct Header := inferInstance
#guard Header.field.count.val == 1
#guard Header.getter.count.fixedSpan.start == 4
#guard Header.layout.width == 12
#guard (Header.layout.encode header).data == #[1, 0, 0, 0, 0x78, 0x56, 0x34, 0x12, 2, 0, 0, 0]
#guard Header.getter.count.read? () ⟨#[1, 9, 8, 7, 0x78, 0x56, 0x34, 0x12, 2, 6, 5, 4]⟩ == some header.count
#guard (Header.getter.count.read? () ⟨#[1, 2]⟩).isNone

theorem count_read {s : Header} {b : ByteArray} (h : Blob.IsImage s (Blob.ofBytes b)) :
    Header.getter.count.read? () b = some s.count :=
  Header.getter.count.read_valid h

@[bytestruct packed]
structure Wire where
  tag : UInt8
  delta : Int16

example : PackedStruct Wire := inferInstance
example : StaticStruct Wire := inferInstance
#guard (Blob.bytes (Wire.mk 42 (-2))).data == #[42, 254, 255]

@[bytestruct]
structure Pair where
  z : UInt16
  a : UInt16

example : PackedStruct Pair := inferInstance
#guard Pair.layout.alignment == 2
#guard (Blob.bytes (Pair.mk 0x1234 0x5678)).data == #[0x34, 0x12, 0x78, 0x56]

-- The outer record has no gaps but must retain the inner relation.
@[bytestruct packed]
structure Envelope where
  prefixByte : UInt8
  item : Header

#guard Envelope.layout.width == 13
example : StaticStruct Envelope := inferInstance
example : True := by
  fail_if_success have _ : BlobLike Envelope := inferInstance
  trivial

theorem nested_image {s : Envelope} {b : Blob} (h : Blob.IsImage s b) :
    ∃ a, (Blob.segment (Envelope.getter.item.span s)).At b a ∧ Blob.IsImage s.item a :=
  Envelope.getter.item.project h

@[bytestruct]
structure Packet where
  data : ByteArray
  checksum : UInt16

example : DynamicStruct Packet := inferInstance
#guard (Packet.getter.checksum.span ⟨⟨#[1]⟩, 0⟩).start == 2
#guard (Packet.getter.checksum.span ⟨⟨#[1, 2, 3]⟩, 0⟩).start == 4

theorem packet_read (s : Packet) :
    Packet.getter.checksum.read? s (Packet.layout.encode s) = some s.checksum :=
  Packet.getter.checksum.read_encode s

@[bytestruct]
structure BytePacket where
  id : UInt8
  data : ByteArray

#guard (Blob.bytes (BytePacket.mk 7 ⟨#[8, 9]⟩)).data == #[7, 8, 9]

@[bytestruct packed dynamic]
structure Variable (α : Type) where
  tag : UInt8
  value : α

example : DynamicStruct (Variable ByteArray) := inferInstance
#guard (Blob.bytes (Variable.mk 7 (⟨#[8, 9]⟩ : ByteArray))).data == #[7, 8, 9]

@[bytestruct packed]
structure Box.{u} (α : Type u) where
  value : α

example : PackedStruct (Box UInt128) := inferInstance
#guard (Box.layout (α := UInt128)).width == 16

inductive Profile where | two
instance : Alignment Profile.two UInt32 := ⟨2, by decide⟩
instance : Alignment Profile.two UInt8 := ⟨1, by decide⟩

@[bytestruct layout=Profile.two]
structure Custom where
  tag : UInt8
  payload : UInt32

#guard Custom.getter.payload.fixedSpan.start == 2
#guard Custom.layout.width == 6

@[c_struct]
structure CHeader where
  tag : UInt8
  stamp : UInt64

#guard CHeader.defaultLayout.size == 16
#guard (CHeader.layout Target.i386SysV).offset CHeader.field.stamp == 4
#guard Blob.width CHeader == 16

def i386 := CHeader.byteLayoutAt Target.i386SysV rfl
#guard Blob.width (Full i386) == 12
#guard Blob.width (Canonical i386) == 12

@[bytestruct]
structure WithAlternate where
  prefixByte : UInt8
  inner : Full i386

#guard WithAlternate.getter.inner.fixedSpan.start == 4
#guard WithAlternate.layout.width == 16

def compact (s : CHeader) : Canonical i386.packed := ⟨s⟩

#guard (Blob.bytes (compact ⟨7, 0x0102030405060708⟩)).data == #[7, 8, 7, 6, 5, 4, 3, 2, 1]
#guard Blob.width (Canonical i386.packed) == 9

example (s : Canonical i386) : (normalize i386).fn ((inclusion i386).fn s) = s :=
  normalize_inclusion i386 s

theorem alternate_read (s : CHeader) :
    (CHeader.getterAt.stamp Target.i386SysV rfl).read? () (i386.encode s) = some s.stamp :=
  (CHeader.getterAt.stamp Target.i386SysV rfl).read_encode s

-- An ABI can be a user-defined table over the stable C scalar IDs.
def oneAlign : ABI.LayoutFn CScalar :=
  ⟨fun id => (ABI.size Target.x86_64SysV id, 1), fun _ => Nat.zero_lt_one⟩

#guard (CHeader.layout oneAlign).size == 9
example : (CHeader.byteLayoutAt oneAlign rfl).width = (CHeader.layout oneAlign).size :=
  CHeader.width_eqAt oneAlign rfl

theorem translate_ids {ι A : Type} (abi : A) [ABI.Aligned abi ι] (code : CScalar → ι)
    (h : ∀ id, ABI.SameLayout Target.x86_64SysV id abi (code id)) :
    CHeader.defaultLayout = (CHeader.record.map code).layout abi :=
  CLayout.Record.layout_map code h CHeader.record

@[c_struct packed]
structure CBox (α : Type) where
  tag : UInt8
  payload : α

example : PackedStruct (CBox UInt32) := inferInstance
#guard (CBox.byteLayout (α := UInt32)).width == 5

@[c_struct]
structure Nested where
  inner : CHeader
  code : UInt16

#guard Nested.byteLayout.width == 24
#guard (Nested.layout Target.i386SysV).size == 16
#guard Blob.width CHeader != (CHeader.layout Target.i386SysV).size

@[c_struct layout=Target.win64]
structure WinLong where
  value : CLayout.Ranked .long Int32

#guard WinLong.defaultLayout.size == 4
#guard (WinLong.layout Target.x86_64SysV).size == 8
#check_failure WinLong.byteLayoutAt Target.x86_64SysV rfl

theorem long_read (s : WinLong) :
    WinLong.getter.value.read? () (Blob.bytes s) = some s.value :=
  WinLong.getter.value.read_encode s

@[c_struct]
structure Measure where
  value : Float

#guard Measure.defaultLayout.size == 8
#check_failure Measure.byteLayout

-- Equal aggregate sizes and alignments can conceal a change to a nested offset.
@[c_struct]
structure SysVInner where
  rank : CLayout.Ranked .long Int64
  count : UInt32
  tag : UInt8
  serial : UInt64

@[c_struct]
structure SysVOuter where
  inner : SysVInner

#guard SysVInner.defaultLayout.field.toPair == (24, 8)
#guard (SysVInner.layout Target.win64).field.toPair == (24, 8)
#guard SysVInner.defaultLayout.offset SysVInner.field.count == 8
#guard (SysVInner.layout Target.win64).offset SysVInner.field.count == 4
#guard SysVOuter.record.fieldStorage Target.x86_64SysV != SysVOuter.record.fieldStorage Target.win64
#guard CHeader.record.fieldStorage Target.x86_64SysV == CHeader.record.fieldStorage Target.i386SysV

-- Replacing only the enclosing plan still calls the original inner encoder.
def outerOnly := SysVOuter.byteLayoutAt Target.win64 (by decide +kernel)
#guard (outerOnly.encode ⟨⟨⟨0⟩, 42, 0, 0⟩⟩).data[8]? == some 42

-- Select the Win64 long carrier and codec before deriving the enclosing record.
@[c_struct layout=Target.win64]
structure WinInner where
  rank : CLayout.Ranked .long Int32
  count : UInt32
  tag : UInt8
  serial : UInt64

@[c_struct layout=Target.win64]
structure WinOuter where
  inner : WinInner

example : WinInner.defaultLayout = SysVInner.layout Target.win64 := rfl

def toWin64? (s : SysVOuter) : Option WinOuter :=
  let x := s.inner
  let rank := x.rank.value.toInt32
  if rank.toInt64 == x.rank.value then some ⟨⟨⟨rank⟩, x.count, x.tag, x.serial⟩⟩ else none

#guard ((toWin64? ⟨⟨⟨0⟩, 42, 0, 0⟩⟩).bind fun x =>
  (WinOuter.byteLayout.encode x).data[4]?) == some 42
#guard (toWin64? ⟨⟨⟨2147483648⟩, 42, 0, 0⟩⟩).isNone

-- Fixed byte schemas provide geometry. Dynamic widths cannot be type constants.
#guard (layoutOf Header).toPair == (12, 4)
#guard (layoutOf Custom).toPair == (6, 2)
#guard (layoutOf (Box UInt128)).toPair == (16, 1)
example : True := by
  fail_if_success have _ : HasLayout Packet := inferInstance
  trivial

-- The selected profile changes the default only. No codec is needed for Measure.
#guard (treeOf Measure).layout == Measure.defaultLayout.field
#guard (treeOf (CBox Float)).layout.toPair == (9, 1)
#guard (treeOf WinLong).layout.toPair == (4, 4)
#guard (treeIn Target.x86_64SysV WinLong).layout.toPair == (8, 8)
#guard (treeIn oneAlign CHeader).layout == (CHeader.layout oneAlign).field
#guard ((treeOf (CBox CHeader)).leafAt? [1, 1]).map (·.path) ==
  some [.member .struct true 1, .name "payload", .member .struct false 1, .name "stamp"]
#guard ((treeIn Target.i386SysV (CBox CHeader)).leafAt? [1, 1]).map (·.offset) == some 5

end Silmaril.ByteStruct.Examples
