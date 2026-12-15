module

public import Silmaril.Prelude.Pun.Masked.Thms
public import Silmaril.Prelude.Pun.Padding.Thms
public import Silmaril.Prelude.Pun.Transfer.Thms
public import Silmaril.Prelude.LayoutRep.Scalar

/-! # Worked image and address checks -/

@[expose] public section
namespace Silmaril.Pun.Tests
open LayoutRep

/-- A two-byte bare union. The short member leaves byte 1 unmarked. -/
inductive Member where
  | short (lo : UInt8)
  | wide (lo hi : UInt8)

def image : Member → ByteArray
  | .short a => ⟨#[a, 0]⟩
  | .wide a b => ⟨#[a, b]⟩

def marks : Member → Nat → Bool
  | .short _, i => i == 0
  | .wide .., _ => true

abbrev word : Layout := ⟨2, 2, by decide⟩

abbrev members : Fixed Member word :=
  .ofMasked _ image (fun x => by cases x <;> rfl) marks

instance : HasLayout Member := ⟨word⟩
instance : HasLayoutRep Member := ⟨members⟩
instance : Selector (layoutRep Member) := inferInstanceAs (Selector members)

abbrev short := Member.short 42
abbrev zero := Member.wide 42 0
abbrev one := Member.wide 42 1

/-- A shared-image relation can link two disjoint singleton images via padding. -/
theorem nontransitive : Pun members members zero short ∧ Pun members members short one ∧
    ¬ Pun members members zero one := by decide +kernel

theorem strict :
    Compatible members members one short ∧ ¬ Conservative members members one short ∧
    Zeroizing members members short zero ∧ ¬ Compatible members members short zero ∧
    ¬ Zeroizing members members short one := by decide +kernel

/-- A marker protocol requires the second byte to be 1. Zero is invalid. -/
abbrev marker : Fixed Unit word :=
  .ofMasked _ (fun _ => image one) (fun _ => show (image one).size = word.size from rfl)
    (fun _ _ => true)

example : Pun members marker short () ∧ ¬ Zeroizing members marker short () := by decide +kernel

example : ¬ Total (Pun members marker) :=
  fun h =>
    let ⟨(), p⟩ := h.exists_target zero
    (by decide +kernel : ¬ Pun members marker zero ()) p

example : ¬ PartialInjection (Pun members members) :=
  fun h => Member.noConfusion (h.functional (Pun.refl members short) nontransitive.2.1)

example : punIn ScalarABI.Target.i386SysV (255 : UInt8) (-1 : Int8) :=
  ⟨_, rfl, rfl⟩

example : conservativePun (65535 : UInt16) (-1 : Int16) :=
  ⟨⟨_, rfl, rfl⟩, fun _ _ => rfl⟩

example : conservativePunIn ScalarABI.Target.i386SysV (255 : UInt8)
    (WithZeros.of (-1 : Int8) : ZeroizedIn ScalarABI.Target.i386SysV Int8) :=
  ⟨⟨_, rfl, rfl, fun i => Bool.noConfusion i.property.2⟩, fun _ _ => rfl⟩

example : ¬ pun (0 : UInt32) (0 : UInt64) :=
  fun h => (by decide : 4 ≠ 8) h.size_eq

/-- Dynamic geometry can include the empty image. Equality of images is
a total bijection here, because the values themselves are byte arrays. -/
abbrev payloads : Model ByteArray (fun b => .packed b.size) :=
  .ofBytes _ id (fun _ => rfl)

local instance : LayoutLike ByteArray := ⟨fun b => .packed b.size⟩
local instance : HasDynamicLayoutRep ByteArray := ⟨payloads⟩

example (a b : ByteArray) : dynamicPun a b ↔ a = b :=
  ofBytes_iff (f := id) (e := id) (wf := fun _ => rfl) (we := fun _ => rfl)

local instance : Bijection (Pun payloads payloads) where
  domain := ⟨ByteArray.empty⟩
  exists_target x := ⟨x, Pun.refl _ _⟩
  toPartialInjection := partialInjection_ofBytes (fun _ _ h => h) (fun _ _ h => h)
  surjective y := ⟨y, Pun.refl _ _⟩

local instance : AlwaysConservative payloads payloads where
  toTotal := inferInstance
  conservative p := ⟨p, fun _ _ => rfl⟩

example : Injection (Pun payloads payloads) := inferInstance
example : AlwaysCompatible payloads payloads := inferInstance
example : ¬ Pun payloads payloads ByteArray.empty (image short) :=
  fun h => (by decide : 0 ≠ 2) h.size_eq

/-- The reverse of the embedding of a single legal opcode is only partial. -/
abbrev opcode : Fixed Unit word := .ofBytes _ (fun _ => image one) (fun _ => rfl)

example : Injection (Pun opcode payloads) where
  domain := ⟨()⟩
  exists_target _ := ⟨image one, _, rfl, rfl⟩
  toPartialInjection := partialInjection_ofBytes (fun _ _ _ => rfl) (fun _ _ h => h)

example : PartialInjection (Pun payloads opcode) :=
  partialInjection_ofBytes (fun _ _ h => h) (fun _ _ _ => rfl)

example : ¬ Injection (Pun payloads opcode) :=
  fun h =>
    let ⟨_, _, a, b⟩ := h.exists_target (image zero)
    (by decide +kernel : image zero ≠ image one) (a.symm.trans b)

/-- Require a zero target in the original image, versus write it after reading. -/
example : ¬ pun one (WithZeros.of short : Zeroized Member) :=
  fun h => (by decide +kernel : ¬ Zeroizing members members short one) (zeroized_target_iff.mp h)

example : (layoutRep (Zeroized Member)).valid (.of short) (clear (marks short) (image one)) :=
  WithZeros.clear_mem (s := members) (x := short) ⟨rfl, by unfold Agree; decide +kernel⟩

def saved : Padded Member := ⟨short, fun _ => 7⟩

example : pun saved (.wide 42 7 : Member) :=
  ⟨Selector.encode (M := layoutRep (Padded Member)) saved, Selector.mem _, ⟨rfl, by
    unfold Agree; decide +kernel⟩⟩

/-- Distinct representatives of one quotient value can supply different target bytes. -/
example : AnyBytes.ofBytes (l := word) (image one) rfl =
    AnyBytes.ofBytes (l := word) (image zero) rfl := Subsingleton.elim _ _

example : compatiblePun (default : ZeroBytes word) (default : AnyBytes word) :=
  ⟨⟨ZeroBytes.image word, rfl, Array.size_replicate⟩, fun _ _ _ => rfl⟩

/-- Alignments 2 and 3 share address 12. Neither divides the other. -/
abbrev triple : Layout := ⟨2, 3, by decide⟩
abbrev s := layoutRep (ZeroBytes word)
abbrev t := layoutRep (ZeroBytes triple)

example : At s t default default 12 := ⟨⟨_, rfl, rfl⟩, by decide, by decide⟩
example : ¬ At s t default default 10 := fun h => (by decide : ¬ 3 ∣ 10) h.2.2
example : Across s t default default 10 9 := ⟨⟨_, rfl, rfl⟩, by decide, by decide⟩

/-- Run this at native speed as well as elaboration time. -/
def regression : Bool :=
  let a : ByteArray := ⟨#[9, 42, 1, 8]⟩
  decide (Pun members members short one) &&
    !decide (Zeroizing members marker short ()) &&
    decide (Compatible members members one short) &&
    Selector.encode (M := layoutRep (Padded Member)) saved == image (.wide 42 7) &&
    Selector.encode (M := layoutRep (Zeroized Member)) (.of short) == image zero &&
    Blob.memmove? a ⟨1, 2⟩ 2 == some ⟨#[9, 42, 42, 1]⟩ &&
    (Blob.memcpyWithin? a ⟨1, 2⟩ 2).isNone &&
    Blob.memcpy? a ⟨1, 2⟩ a 1 == some a

theorem regression_passes : regression = true := by decide +kernel

end Silmaril.Pun.Tests
