module

public import Silmaril.Prelude.TypeFamily.Thms
public import Silmaril.Prelude.TypeFamily.Catalogue
public import Silmaril.Prelude.LayoutRep.Scalar
import Silmaril.Prelude.LayoutRep.Blob
meta import Silmaril.Prelude.TypeFamily.Geometry
meta import Silmaril.Prelude.TypeFamily.Catalogue
meta import Silmaril.Prelude.LayoutRep.Scalar

/-! # Family projections, selections and ABI-dependent carriers -/

@[expose] public section
namespace Silmaril.TypeFamily.Examples

open ScalarABI

def positive : TypeFamily Nat := ⟨fun n => 0 < n⟩

example : positive.code 1 := Nat.zero_lt_succ _

def packet := Entry.payloads rust

def active : packet.code .bool := true

theorem packet_sound (v : packet.Value) :
    (rust v.1).model.valid v.2 (flatten (Entry.liftSelector rust) v).out :=
  flatten_valid (Entry.liftSelector rust) v

#guard ((Entry.liftSelector rust).encode ⟨.bool, active⟩).data == #[1]
#guard ((rust .char).select.encode '🦀').data == #[0x80, 0xf9, 1, 0]

theorem boolean_rejects_two (x : Bool) : ¬(rust .bool).model.valid x ⟨#[2]⟩ := by
  change ¬(⟨#[2]⟩ : ByteArray) = ByteVec.toByteArray (ByteVec.ofNatWrap 1 x.toNat)
  cases x <;> decide +kernel

example : ∃ x, (Entry.raw (.packed 1)).model.valid x ⟨#[2]⟩ :=
  Entry.raw_covers _ _ rfl

example : (c .long).El = ByteVec 8 := rfl
example : (cAt .win64 .long).El = ByteVec 4 := rfl
example : (cAt .i386SysV .pointer).El = Entry.Address 4 := rfl
example : (rustAt .i386SysV .usize).El = ByteVec 4 := rfl

def counter : Chosen Target := ⟨Bundle.inABIs Target UInt64, .i386SysV⟩

def wireCounter : Both Target :=
  counter.toBundle.withDefault (Entry.ofWord (.packed 8) UInt64 UInt64.toBitVec).fixed

#guard (counter.both.default.rep ()).layout.align == 4
#guard (wireCounter.default.rep ()).layout.align == 1
#guard (wireCounter.abis.rep .x86_64SysV).layout.align == 8

example (x : UInt32) : (layoutRep UInt32).valid x (flattenOf x).out :=
  flatten_valid _ x

example (x : UInt64) :
    (layoutRepIn Target.i386SysV UInt64).valid x (flattenIn Target.i386SysV x).out :=
  flatten_valid _ x

/-- The index need not be finite. This family stores a counter for each channel. -/
abbrev counters : TypeFamily Nat := ⟨fun _ => UInt64⟩

example (i : Nat) : (counters.fixed i).layout = counters.layouts i := rfl

example (i : Nat) (t : Target) :
    (counters.fixedIn t i).layout = counters.layoutsIn t i := rfl

example (b : ByteArray) : (flattenDynamic b).out = b := Blob.out_ofBytes b

example (v : packet.Value) :
    (Entry.lift rust).model.image.IsImage v (flatten (Entry.liftSelector rust) v) :=
  flatten_valid (Entry.liftSelector rust) v

/-- An unused one-byte slot. Marking its byte is sound even though all fillings are valid. -/
def reserved : Dynamic Unit where
  geometry _ := .packed 1
  model := {
    valid _ b := b.size = 1
    mask _ _ := true
    nonempty _ := ⟨⟨#[0]⟩, rfl⟩
    size_eq h := h
    padding_irrel h hs _ := hs.trans h }

theorem reserved_imprecise : ¬reserved.model.Precise := by
  intro h
  obtain ⟨_, _, ha, hs, _, hb⟩ := h () 0 rfl
  exact hb (hs.trans ha)

def slots : TypeFamily Nat := ⟨fun _ => Unit⟩

example : ¬(slots.lift (fun _ => reserved)).model.NoPadding :=
  fun h => reserved_imprecise (((slots.lift_noPadding_iff _).mp h 0).1)

def arms : List CScalar := [.int, .long, .int]
def third : Fin arms.length := ⟨2, by decide⟩

def payload (t : Target) := unionOf (ABI.field t) arms

#guard (payload .win64).field.toPair == (4, 4)
#guard (payload .x86_64SysV).field.toPair == (8, 8)
#guard (unionOf (ABI.field Target.x86_64SysV) arms true).field.toPair == (8, 1)
#guard (unionOf id ([] : List Layout)).field.toPair == (0, 1)

example (t : Target) : (payload t).offset third = 0 := union_offset _ _ _

def orderedC := (Entry.payloads c).ordered arms

def count : orderedC.code third := ByteVec.ofNatWrap 4 1000

#guard ((Entry.liftSelector (fun i : Fin arms.length => c (arms.get i))).encode
  ⟨third, count⟩).data == #[0xe8, 3, 0, 0]

/-- Inferred adapters work at arbitrary indices, without unpacking a selector. -/
example {A ι : Type} (p : A) [ABI.Aligned p ι]
    (es : ∀ k : ι, Entry (ABI.field p k)) (k : ι) (x : (Entry.family es).code k) :
    ((Entry.family es).fixed k).model.valid x (flattenOf x).out ∧
    ((Entry.family es).fixedIn p k).model.valid x (flattenIn p x).out ∧
    ((Entry.family es).dynamic k).model.valid x (flattenDynamic x).out :=
  ⟨flatten_valid _ x, flatten_valid _ x, flatten_valid _ x⟩

abbrev typedRust := Entry.family rust

def live : typedRust.code .bool := ⟨true⟩
def message : typedRust.Value := ⟨.bool, live⟩

#guard (LayoutRep.Selector.encode ((Entry.family rust).fixed .bool).model live).data == #[1]
#guard (LayoutRep.Selector.encode (typedRust.lift typedRust.dynamic).model message).data == #[1]
example : flattenDynamic message = flattenOf live := rfl
example : (typedRust.fixedIn Target.i386SysV (.number .u64)).layout.align = 4 := rfl

abbrev typedC := Entry.family c
def sample : typedC.code .double := ⟨ByteVec.ofNatWrap 8 0x3ff0000000000000⟩

#guard (typedC.fixed .double).layout.toPair == (8, 8)
#guard (typedC.fixedIn Target.i386SysV .double).layout.toPair == (8, 4)
#guard (LayoutRep.Selector.encode (typedC.fixedIn Target.i386SysV .double).model sample).data ==
  #[0, 0, 0, 0, 0, 0, 0xf0, 0x3f]
#guard (unionOf (typedC.layoutsIn Target.x86_64SysV) arms).field.toPair == (8, 8)

example : LayoutRep.Selector (((typedC.ordered arms).dynamic third).model) := inferInstance
example (t : Target) : HasDynamicLayoutRep (Entry.family (cAt t)).Value := inferInstance
example : LayoutRep.Selector ((Entry.family witScalar).fixedIn WitABI.canonical .char).model :=
  inferInstance
example : LayoutRep.Selector ((Entry.family wasmNumeric).fixed .i32).model := inferInstance

-- Equal layouts do not make distinct codes interchangeable.
example (_x : typedC.code .int) : True := by
  fail_if_success have _ : typedC.code .unsignedInt := _x
  trivial

example : True := by
  fail_if_success have _ : HasLayoutIn Target.win64 (typedC.El .long) := inferInstance
  fail_if_success have _ : HasLayoutIn Target.i386SysV (typedRust.El .usize) := inferInstance
  trivial

end Silmaril.TypeFamily.Examples
