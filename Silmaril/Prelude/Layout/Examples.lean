module

import Silmaril.Prelude.Layout.Thms
import Silmaril.Prelude.Layout.Refinement.Thms
import Silmaril.Prelude.CLayout.Examples

/-! Layout queries for C records, opaque declarations and allocation requirements. -/

namespace Silmaril.Layout.Examples

open ScalarABI (Target CScalar)
open OffsetSet.Placement (place)
open CLayout.Examples (envelope)

/-- C struct containing a union and an array of records, from the compiler probe. -/
inductive Envelope
instance : CLayout.HasType Envelope := ⟨(envelope false).ty⟩

example : (layoutOf Envelope).toPair = (64, 8) := by decide +kernel
example : (layoutIn Target.win64 Envelope).toPair = (48, 8) := by decide +kernel
example : (layoutIn Target.i386SysV Envelope).toPair = (36, 4) := by decide +kernel

-- A resolved record is a layout descriptor in its own right.
def record : CLayout.Layout 4 := (envelope false).defaultLayout
example : (record : Layout) = layoutOf Envelope := rfl
example : LayoutLike.alignment record = (layoutOf Envelope).alignment := rfl
example : SizeLike.size record = byteSizeOf Envelope := rfl

-- A total function can interpret C leaves without being a built-in Target.
def table (c : CScalar) : Layout := ABI.field Target.i386SysV c
example : byteSizeIn table Envelope = 36 := by decide +kernel

section
-- A consumer's default wins even when the type also has a C description.
local instance : HasLayout Envelope := ⟨(envelope true).defaultLayout.field⟩

example : byteSizeOf Envelope = 50 := by decide +kernel
example : partialLayoutOf Envelope = .ok (layoutOf Envelope) := rfl
example : byteSizeIn Target.x86_64SysV Envelope = 64 := by decide +kernel
end

inductive Digest
instance : HasSize Digest := ⟨32⟩
example : byteSizeOf Digest = 32 := rfl

-- An incomplete declaration has no object layout. A pointer to it does.
inductive Handle
instance (abi : Target) : HasPartialLayoutIn abi Handle := ⟨.error .opaque⟩

def lookup (abi : Target) : String → Result
  | "handle" => partialLayoutIn abi Handle
  | "handle*" => .ok (ABI.field abi CScalar.pointer)
  | _ => .error .unknown

example : partialLayoutOf Handle = .error .opaque := rfl
example : True := by
  fail_if_success have : HasLayout Handle := inferInstance
  fail_if_success have : HasLayoutIn Target.win64 Handle := inferInstance
  trivial
example : ABI.lookupLayouts (lookup Target.win64) ["handle*", "handle", "?"] =
    .error .opaque := rfl
example : ABI.lookupLayout (lookup Target.i386SysV) "?" = .error .unknown := rfl
example : ofPair (4, 0) = .error .invalidAlignment := rfl

def three : Alignment := ⟨3, by decide⟩
def four : Alignment := Alignment2.mk 2

example : ¬three ≤ four ∧ ¬four ≤ three := by decide
example : (AlignedNat.roundUp (three.join four) 13).val = 24 := by decide
example : Alignment2.ofNat? 3 = none := by decide
example : Alignment2.ofNat? 0 = none := by decide
example : (place [layoutOf UInt8, ofSizeAlign 0 four, ofSizeAlign 4 three]).map
    (·.span.start) = [0, 4, 6] := by decide +kernel

open CategoryTheory Institution

example {a b c : Layout} (h : Refines b a) (k : Refines c b) : a ⟶ c :=
  homOfLE h ≫ homOfLE k

def ptrSlot : Sentence String := ⟨"handle*", layoutOf UInt64⟩
example : Satisfies (lookup Target.win64) ptrSlot := by decide +kernel
example : ¬Satisfies (lookup Target.i386SysV) ptrSlot := by decide +kernel
example : ¬Satisfies (lookup Target.win64) ⟨"handle", .packed 0⟩ := by decide +kernel

-- Completing a declaration leaves the pointer requirement unchanged.
def before : Table Bool := ⟨fun ptr => if ptr then .ok (layoutOf UInt64) else .error .opaque⟩
def after : Table Bool := ⟨fun ptr => if ptr then .ok (layoutOf UInt64) else .ok (layoutOf Envelope)⟩

def completeHandle : before ⟶ after :=
  homOfLE (by intro ptr l h; cases ptr <;> simp_all [before, after])

example (s : Sentence Bool) : Satisfies before.lookup s → Satisfies after.lookup s :=
  Table.satisfies_of_hom completeHandle s

-- A larger successful answer refines capacity but changes known geometry.
example : ¬(Table.ofABI (ι := Unit) (fun _ : Unit => layoutOf UInt64)).Extends
    (Table.ofABI (fun _ : Unit => layoutOf UInt32)) := by
  intro h
  have e := h () (layoutOf UInt32) rfl
  exact absurd (congrArg (fun r : Result => r.toOption.map (·.size)) e) (by decide)

end Silmaril.Layout.Examples
