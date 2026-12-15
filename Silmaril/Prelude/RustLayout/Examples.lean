module

import Silmaril.Prelude.RustLayout.Thms
import Silmaril.Prelude.ByteStruct.Defs
import Silmaril.Prelude.ABI.Placement.Thms

/-! Rust Layout documentation examples and target limits, checked by the kernel. -/

namespace Silmaril.RustLayout

open ScalarABI ScalarABI.Target

private def bytes (s a : Nat) (h : Valid x86_64SysV s a := by decide +kernel) :
    Rust.Layout x86_64SysV := ⟨s, a, h⟩

example : (bytes 16 8).alignTo? 32 = some (bytes 16 32) := by decide +kernel
example : (bytes 16 8).alignTo? 2 = some (bytes 16 8) := by decide +kernel
example : (bytes 16 8).alignTo? 3 = none := by decide +kernel
example : (bytes 16 8).alignTo? 0 = none := by decide +kernel
example : (bytes 9 4).padToAlign = bytes 12 4 := by decide +kernel

example : (bytes 12 4).repeat? 3 = some (bytes 36 4, 12) := by decide +kernel
example : (bytes 6 4).repeat? 3 = some (bytes 22 4, 8) := by decide +kernel
example : (bytes 6 4).repeat? 0 = some (bytes 0 4, 8) := by decide +kernel
example : (bytes 6 4).repeatPacked? 3 = some (bytes 18 4) := by decide +kernel
example : (bytes 6 4).array? 3 = none := by decide +kernel
example : (bytes 6 4).padToAlign.array? 3 = some (bytes 24 4) := by decide +kernel
example : (bytes 0 16).array? (usizeMax x86_64SysV) = some (bytes 0 16) := by decide +kernel
example : (bytes 0 16).repeat? (2 ^ 64) = none := by decide +kernel

example : (bytes 5 2).extend? (bytes 1 8) = some (bytes 9 8, 8) := by decide +kernel
example : (bytes 5 2).extendPacked? (bytes 1 8) = some (bytes 6 2) := by decide +kernel
example : (bytes 5 2).extend? (bytes 0 8) = some (bytes 8 8, 8) := by decide +kernel

example : (fromSizeAlign? i386SysV (2 ^ 31 - 1) 1).isSome := by decide +kernel
example : fromSizeAlign? i386SysV (2 ^ 31 - 1) 2 = none := by decide +kernel
example : (fromSizeAlign? win64 (2 ^ 31 - 1) 2).isSome := by decide +kernel
example : (fromSizeAlign? i386SysV 0 (2 ^ 31)).isSome := by decide +kernel
example : fromSizeAlign? i386SysV 0 (2 ^ 32) = none := by decide +kernel
example : fromSizeAlign? win64 1 (2 ^ 63) = none := by decide +kernel
example : (bytes (2 ^ 63 - 1) 1).extend? (bytes 0 2) = none := by decide +kernel
example : (bytes 16 16).array? (2 ^ 59) = none := by decide +kernel

private def tags : List RustScalar := [.number .u8, .number .u128, .bool]
private def plan := ABI.natural x86_64SysV tags

example : plan.spans.map Span.start = [0, 16, 32] := rfl
example : ofPlan? x86_64SysV plan false = some (bytes 33 16) := by decide +kernel
example : ofPlan? x86_64SysV plan true = some (bytes 48 16) := by decide +kernel
example : ofField? i386SysV ⟨3, 3, by decide⟩ = none := by decide +kernel
example (t : Target) (xs : List RustScalar) :
    (ABI.natural t xs).SameGeometry (ABI.natural t (xs.map (RustLayout.BoundedLike.toLayout t))) :=
  ABI.natural_map (RustLayout.BoundedLike.toLayout t) xs

-- Both imports must coexist. The Rust certificate is profile-specific and
-- the general descriptor observes the checked layout without rounding its size.
example {t : Target} (l : RustLayout t) : (l : Silmaril.Layout) = l.toField := rfl
example {t : Target} (l : RustLayout t) : ofField? t (LayoutLike.layout l) = some l := ofField?_toField l
example : LayoutLike.size (BoundedLike.toLayout x86_64SysV Scalar.u64) = byteSizeOf UInt64 := rfl

private def packet : List Layout := [layoutOf UInt8, bytes 0 4, bytes 5 2]
example : (sequence? x86_64SysV packet).map
    (fun (l, rows) => (l.size, l.align, rows.map (·.span.start))) =
    some (9, 4, [0, 4, 4]) := by decide +kernel
example : (sequence? x86_64SysV packet true).map (·.1.size) = some 12 := by decide +kernel
example : (sequence? i386SysV []).map (·.1.toField.toPair) = some (0, 1) := by decide +kernel
example : sequence? i386SysV [⟨0, 3, by decide⟩] = none := by decide +kernel
example : sequence? i386SysV [⟨0, 2 ^ 32, by decide⟩] = none := by decide +kernel
-- Both fields fit individually. The aggregate exceeds the target's signed limit.
example : sequence? i386SysV [.packed (2 ^ 31 - 1), .packed 1] = none := by decide +kernel

end Silmaril.RustLayout
