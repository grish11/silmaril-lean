module

public import Silmaril.Prelude.TypeFamily.Entry
public import Silmaril.Prelude.LayoutRep.Thms
public import Silmaril.Prelude.ByteVec.Thms

/-! # Selected representations for scalar storage codes -/

@[expose] public section
namespace Silmaril.TypeFamily

universe u

namespace Entry

/-- Singleton policy for fully specified little-endian words. -/
def ofWord (l : Layout) (T : Type u) (word : T → ByteVec l.size) : Entry l :=
  let encode x := ByteVec.toByteArray (word x)
  let width x := ByteVec.toByteArray_size (word x)
  ⟨T, .ofBytes _ encode width, ⟨encode, fun _ => rfl⟩⟩

theorem ofWord_valid (l : Layout) (T : Type u) (word : T → ByteVec l.size) (x : T) (b : ByteArray) :
    (ofWord l T word).model.valid x b ↔ b = ByteVec.toByteArray (word x) := Iff.rfl

theorem ofWord_noPadding (l : Layout) (T : Type u) (word : T → ByteVec l.size) :
    (ofWord l T word).model.NoPadding :=
  LayoutRep.Model.ofBytes_noPadding _ _ (fun x => ByteVec.toByteArray_size (word x))

/-- All bit patterns, with no semantic validity restriction. -/
def raw (l : Layout) : Entry l := ofWord l (ByteVec l.size) id

theorem raw_covers (l : Layout) (b : ByteArray) (h : b.size = l.size) :
    ∃ x, (raw l).model.valid x b :=
  ⟨ByteVec.ofByteArray _ b h, (ByteVec.ofByteArray_toByteArray b h).symm⟩

/-- The lowered representation uses exactly zero and one. -/
def boolean : Entry (ABI.field ScalarABI.WitABI.canonical ScalarABI.WitScalar.bool) :=
  ofWord _ Bool (fun x => ByteVec.ofNatWrap 1 x.toNat)

/-- Lean Char carries the Unicode scalar validity invariant. -/
def character : Entry (ABI.field ScalarABI.WitABI.canonical ScalarABI.WitScalar.char) :=
  ofWord _ Char (fun x => x.val.toBitVec)

/-- Slot contents only. No evidence of provenance, bounds or dereferenceability. -/
structure Address (n : Nat) where
  bits : ByteVec n

def address (l : Layout) : Entry l := ofWord l (Address l.size) Address.bits

end Entry

open ScalarABI

/-- Integer ranks use width-indexed bit vectors (signed view via toInt).
Floating-point slots preserve the entire bit pattern. -/
def cAt (t : Target) : (k : CScalar) → Entry (ABI.field t k)
  | .pointer => .address _
  | _ => .raw _

abbrev c := cAt .x86_64SysV

def rustAt (t : Target) : (k : RustScalar) → Entry (ABI.field t k)
  | .bool => .boolean
  | .char => .character
  | .number _ | .usize | .isize => .raw _

abbrev rust := rustAt .x86_64SysV

/-- Enable automatic pairing for codes on a catalogue's portable list.
The pairing must still prove equality of the actual payload types. -/
class Entry.Portable (listed : Bool) : Prop where
  supported : listed = true

instance : Entry.Portable true := ⟨rfl⟩

abbrev portableC : CScalar → Bool
  | .long | .unsignedLong | .pointer => false
  | _ => true

instance (priority := low) (t s : Target) (k : CScalar) [h : Entry.Portable (portableC k)] :
    Entry.Paired (cAt t) k s :=
  ⟨cAt s k, by
    have ok := h.supported
    cases k <;> first | rfl | contradiction | cases t <;> cases s <;> rfl⟩

instance (priority := low) (t s : Target) : Entry.Paired (rustAt t) .bool s :=
  ⟨rustAt s .bool, rfl⟩

instance (priority := low) (t s : Target) : Entry.Paired (rustAt t) .char s :=
  ⟨rustAt s .char, rfl⟩

instance (priority := low) (t s : Target) (k : Scalar) :
    Entry.Paired (rustAt t) (.number k) s :=
  ⟨rustAt s (.number k), by cases k <;> first | rfl | cases t <;> cases s <;> rfl⟩

def witScalar : (k : WitScalar) → Entry (ABI.field WitABI.canonical k)
  | .bool => .boolean
  | .char => .character
  | _ => .raw _

def wasmNumeric (k : WasmNumeric) : Entry (ABI.field WasmABI.linearMemory k) := .raw _

end Silmaril.TypeFamily
