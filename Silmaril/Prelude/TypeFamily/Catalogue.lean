module

public import Silmaril.Prelude.TypeFamily.Bundles
public import Silmaril.Prelude.LayoutRep.Thms
public import Silmaril.Prelude.ByteVec.Thms

/-! # Selected representations for scalar storage codes -/

@[expose] public section
namespace Silmaril.TypeFamily

universe i u

/-- A carrier, a model at the specified layout and an executable selection.
Keeping the layout as an index prevents drift from the ABI table. -/
structure Entry (layout : Layout) where
  El : Type u
  model : LayoutRep.Fixed El layout
  select : LayoutRep.Selector model

namespace Entry

variable {l : Layout} {ι : Type i} {fields : ι → Layout}

instance : CoeSort (Entry.{u} l) (Type u) := ⟨El⟩

def fixed (e : Entry l) : Fixed e.El := ⟨l, e.model⟩

def bundle (e : Entry l) : Default := ⟨e.El, fun _ => e.fixed⟩

def family (es : ∀ k, Entry.{u} (fields k)) : TypeFamily ι := ⟨fun k => (es k).El⟩

/-- A family selected by an external code, including a list indexed by Fin. -/
def lift (es : ∀ k, Entry.{u} (fields k)) : Dynamic (family es).Value :=
  (family es).lift fun k => (es k).fixed.dynamic

@[instance_reducible] def liftSelector (es : ∀ k, Entry.{u} (fields k)) :
    LayoutRep.Selector (lift es).model :=
  (family es).liftSelector (fun k => (es k).fixed.dynamic) (fun k => (es k).select)

def ofType (T : Type u) [HasLayout T] [HasLayoutRep T] [s : LayoutRep.Selector (layoutRep T)] :
    Entry (layoutOf T) := ⟨T, layoutRep T, s⟩

def inABI {A : Type i} (abi : A) (T : Type u) [HasLayoutIn abi T] [HasLayoutRepIn abi T]
    [s : LayoutRep.Selector (layoutRepIn abi T)] : Entry (layoutIn abi T) :=
  ⟨T, layoutRepIn abi T, s⟩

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

def c := cAt .x86_64SysV

def rustAt (t : Target) : (k : RustScalar) → Entry (ABI.field t k)
  | .bool => .boolean
  | .char => .character
  | .number _ | .usize | .isize => .raw _

def rust := rustAt .x86_64SysV

def witScalar : (k : WitScalar) → Entry (ABI.field WitABI.canonical k)
  | .bool => .boolean
  | .char => .character
  | _ => .raw _

def wasmNumeric (k : WasmNumeric) : Entry (ABI.field WasmABI.linearMemory k) := .raw _

end Silmaril.TypeFamily
