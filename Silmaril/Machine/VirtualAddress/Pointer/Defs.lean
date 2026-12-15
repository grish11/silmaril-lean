module

public import Silmaril.Machine.VirtualAddress.Defs
public import Silmaril.Prelude.Niche.Types

/-! # Word restrictions for virtual pointers

The nullable form admits zero even for the high half and interior endpoints.
All nonzero words must satisfy the existing address checks.
-/

@[expose] public section
namespace Silmaril.Machine.VirtualAddress

def Ptr.accept (w : Width) (p : Part) (e : Endpoints) (nullable : Bool) (r : UInt64) : Prop :=
  (r = 0 ∧ nullable = true) ∨ (r ≠ 0 ∧ InRange w p r ∧ e.allows r)

instance (w p e n) : DecidablePred (Ptr.accept w p e n) := fun r => by
  unfold Ptr.accept
  infer_instance

/-- Stored as an unsigned 64-bit word on every target. -/
abbrev Ptr (w : Width) (p : Part) (e : Endpoints) (nullable : Bool) :=
  Restricted UInt64 (Ptr.accept w p e nullable)

abbrev VPtr48 := Ptr .w48 .both .full false
abbrev VPtr48? := Ptr .w48 .both .full true
abbrev VPtr57 := Ptr .w57 .both .full false
abbrev VPtr57? := Ptr .w57 .both .full true
abbrev VPtr64 := Ptr .w64 .both .full false
abbrev VPtr64? := Ptr .w64 .both .full true

abbrev LPtr48 := Ptr .w48 .low .full false
abbrev LPtr48? := Ptr .w48 .low .full true
abbrev LPtr57 := Ptr .w57 .low .full false
abbrev LPtr57? := Ptr .w57 .low .full true
abbrev LPtr64 := Ptr .w64 .low .full false
abbrev LPtr64? := Ptr .w64 .low .full true

abbrev HPtr48 := Ptr .w48 .high .full false
abbrev HPtr48? := Ptr .w48 .high .full true
abbrev HPtr57 := Ptr .w57 .high .full false
abbrev HPtr57? := Ptr .w57 .high .full true
abbrev HPtr64 := Ptr .w64 .high .full false
abbrev HPtr64? := Ptr .w64 .high .full true

abbrev VPtr48Interior := Ptr .w48 .both .interior false
abbrev VPtr48Interior? := Ptr .w48 .both .interior true
abbrev VPtr57Interior := Ptr .w57 .both .interior false
abbrev VPtr57Interior? := Ptr .w57 .both .interior true
abbrev VPtr64Interior := Ptr .w64 .both .interior false
abbrev VPtr64Interior? := Ptr .w64 .both .interior true

abbrev LPtr48Interior := Ptr .w48 .low .interior false
abbrev LPtr48Interior? := Ptr .w48 .low .interior true
abbrev LPtr57Interior := Ptr .w57 .low .interior false
abbrev LPtr57Interior? := Ptr .w57 .low .interior true
abbrev LPtr64Interior := Ptr .w64 .low .interior false
abbrev LPtr64Interior? := Ptr .w64 .low .interior true

abbrev HPtr48Interior := Ptr .w48 .high .interior false
abbrev HPtr48Interior? := Ptr .w48 .high .interior true
abbrev HPtr57Interior := Ptr .w57 .high .interior false
abbrev HPtr57Interior? := Ptr .w57 .high .interior true
abbrev HPtr64Interior := Ptr .w64 .high .interior false
abbrev HPtr64Interior? := Ptr .w64 .high .interior true

namespace Ptr

variable {w : Width} {p : Part} {e : Endpoints} {n : Bool}

abbrev raw (x : Ptr w p e n) : UInt64 := x.value

def ofUInt64? (r : UInt64) : Option (Ptr w p e n) := Restricted.of? r

instance : Null (Ptr w p e true) := ⟨⟨0, .inl ⟨rfl, rfl⟩⟩⟩

theorem live (x : Ptr w p e false) : x.raw ≠ 0 ∧ InRange w p x.raw ∧ e.allows x.raw :=
  x.allowed.resolve_left (fun h => Bool.noConfusion h.2)

def toAddress (x : Ptr w p e false) : Address w p e :=
  ⟨x.raw, x.live.2.1, x.live.2.2⟩

def ofAddress (x : Address w p e) (h : x.raw ≠ 0) : Ptr w p e false :=
  ⟨x.raw, .inr ⟨h, x.inRange, x.allowed⟩⟩

def toNullable (x : Ptr w p e false) : Ptr w p e true := ⟨x.raw, .inr x.live⟩

def toNonNull (x : Ptr w p e false) : NonNull (Ptr w p e true) :=
  ⟨x.toNullable, fun h => x.live.1 (congrArg raw h)⟩

def ofNonNull (x : NonNull (Ptr w p e true)) : Ptr w p e false :=
  ⟨x.value.raw, .inr (x.value.allowed.resolve_left fun h =>
    x.allowed (Restricted.ext h.1))⟩

end Ptr
end Silmaril.Machine.VirtualAddress
