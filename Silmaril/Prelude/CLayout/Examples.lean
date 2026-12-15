module

public import Silmaril.Prelude.CLayout.Thms

/-! Executable fixtures for the compiler comparisons in the C layout guide. -/

@[expose] public section
namespace Silmaril.CLayout.Examples

open ScalarABI (Target CScalar)

def inner : Record CScalar 2 where
  members i := if i = 0 then .leaf .char else .leaf .long

/-- Largest width and strongest alignment come from different arms. -/
def payload : Record CScalar 2 where
  kind := .union
  members i := if i = 0 then .array (.leaf .char) 9 else .leaf .double

def envelope (packed : Bool) : Record CScalar 4 where
  packed := packed
  members i := match i.val with
    | 0 => .leaf .char
    | 1 => payload.ty
    | 2 => .array inner.ty 2
    | _ => .leaf .char

def summary {n : Nat} (l : Layout n) : Nat × Nat × List Nat :=
  (l.size, l.alignment, l.rows.map (·.span.start))

example : summary inner.defaultLayout = (16, 8, [0, 8]) := by decide +kernel
example : summary (inner.layout Target.win64) = (8, 4, [0, 4]) := by decide +kernel
example : summary payload.defaultLayout = (16, 8, [0, 0]) := by decide +kernel
example : summary { payload with packed := true }.defaultLayout = (9, 1, [0, 0]) := by decide +kernel
example : summary (envelope false).defaultLayout = (64, 8, [0, 8, 24, 56]) := by decide +kernel
example : summary ((envelope false).layout Target.i386SysV) = (36, 4, [0, 4, 16, 32]) := by decide +kernel
example : summary ((envelope false).layout Target.win64) = (48, 8, [0, 8, 24, 40]) := by decide +kernel
example : summary (envelope true).defaultLayout = (50, 1, [0, 1, 17, 49]) := by decide +kernel
example : (envelope true).defaultLayout.offset 2 + inner.defaultLayout.size +
    inner.defaultLayout.offset 1 = 41 := by decide +kernel

-- Geometry for C long can change independently of the Lean carrier.
example : (storage (Ranked .long Int64) .win64).size = 4 := rfl
example : (storage Int64 .win64).size = 8 := rfl
example : (storage (Ranked .long Int64)).size = 8 := rfl

def family : Family CScalar 2 where
  count _ := 2
  record i := if i = 0 then inner else payload

def pair : Record (Fin 2) 2 where
  members := .leaf

example : summary (pair.layout (family.profile Target.i386SysV)) = (20, 4, [0, 8]) := by
  decide +kernel

example (k : Kind) : summary (aggregate k false (n := 0) Fin.elim0) = (0, 1, []) := by
  cases k <;> decide +kernel

-- A leaf translation between numeric and Rust repr(C) fields lifts to every record.
example {n : Nat} (r : Record ScalarABI.Scalar n) (t : Target) :
    r.layout t = (r.map ScalarABI.RustScalar.number).layout t :=
  Record.layout_map _ (fun k => (ScalarABI.rust_number t k).symm) r

end Silmaril.CLayout.Examples
