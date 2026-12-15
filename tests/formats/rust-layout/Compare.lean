module

import Silmaril.Prelude.RustLayout.Defs
meta import Silmaril.Prelude.RustLayout.Defs

/-! Generate compile-time assertions from Lean observations. No cross-linker is needed. -/

open Silmaril Silmaril.ScalarABI

private def rustTypes : List (String × RustScalar) :=
  [("i8", .number .i8), ("u8", .number .u8), ("i16", .number .i16), ("u16", .number .u16),
   ("i32", .number .i32), ("u32", .number .u32), ("i64", .number .i64), ("u64", .number .u64),
   ("i128", .number .i128), ("u128", .number .u128), ("f32", .number .f32), ("f64", .number .f64),
   ("bool", .bool), ("char", .char), ("isize", .isize), ("usize", .usize)]

private def cTypes : List (String × CScalar) :=
  [("char", .char), ("signed char", .signedChar), ("unsigned char", .unsignedChar),
   ("short", .short), ("unsigned short", .unsignedShort), ("int", .int), ("unsigned", .unsignedInt),
   ("long", .long), ("unsigned long", .unsignedLong), ("long long", .longLong),
   ("unsigned long long", .unsignedLongLong), ("float", .float), ("double", .double),
   ("void *", .pointer)]

private def checkC (ty : String) (p : Nat × Nat) : String :=
  s!"_Static_assert(sizeof({ty}) == {p.1} && _Alignof({ty}) == {p.2}, \"{ty}\");\n"

private def c (t : Target) : String := Id.run do
  let mut out := ""
  for (ty, tag) in cTypes do
    out := out ++ checkC ty (ABI.layout t tag)
  if t == .x86_64SysV then
    out := out ++ checkC "__int128" (ABI.layout Target.x86_64SysV CInt128.signed)
    out := out ++ checkC "unsigned __int128" (ABI.layout Target.x86_64SysV CInt128.unsigned)
  return out

private def check {t : Target} (expr : String) (expected : Option (RustLayout t)) : String :=
  match expected with
  | none => s!"assert!(({expr}).is_err());\n"
  | some l => s!"let v = get({expr}); assert!(v.size() == {l.size} && v.align() == {l.align});\n"

private def checkPair {t : Target} (expr : String)
    (expected : Option (RustLayout t × Nat)) : String :=
  match expected with
  | none => s!"assert!(({expr}).is_err());\n"
  | some (l, n) =>
    s!"let (v, i) = pair({expr}); assert!(i == {n} && v.size() == {l.size} && v.align() == {l.align});\n"

private def rust (t : Target) : String := Id.run do
  let mut out := "use std::alloc::{Layout, LayoutError};
#[repr(align(16))]
struct Empty;
#[repr(C)]
struct Record { a: u8, b: u128, c: bool }
const fn get(r: Result<Layout, LayoutError>) -> Layout {
    match r { Ok(v) => v, Err(_) => panic!() }
}
const fn pair(r: Result<(Layout, usize), LayoutError>) -> (Layout, usize) {
    match r { Ok(v) => v, Err(_) => panic!() }
}
const _: () = {
"
  let m := RustLayout.isizeMax t
  let u := RustLayout.usizeMax t
  out := out ++ s!"assert!(isize::MAX as usize == {m} && usize::MAX == {u});\n"
  for (ty, tag) in rustTypes do
    let l := RustLayout.BoundedLike.toLayout t tag
    out := out ++ check s!"Ok(Layout::new::<{ty}>())" (some l)
    for n in [0, 3, m / l.size, m / l.size + 1, u] do
      out := out ++ check s!"Layout::array::<{ty}>({n})" (l.array? n)
  let empty := RustLayout.fromSizeAlign? t 0 16
  out := out ++ check "Layout::array::<Empty>(usize::MAX)" (empty.bind (·.array? u))
  let plan := ABI.natural t [RustScalar.number .u8, .number .u128, .bool]
  out := out ++ check "Ok(Layout::new::<Record>())" (RustLayout.ofPlan? t plan true)
  let sequence := RustLayout.sequence? t plan.fields true
  out := out ++ check "Ok(Layout::new::<Record>())" (sequence.map Prod.fst)
  for (name, span) in ["a", "b", "c"].zip plan.spans do
    out := out ++ s!"assert!(std::mem::offset_of!(Record, {name}) == {span.start});\n"
  let inputs := [(0, 1), (0, 16), (1, 1), (5, 2), (6, 4), (12, 4), (16, 16), (1, 8),
    (m, 1), (m, 2), (m - 7, 8), (m + 1, 1), (u, 1), (1, 3), (0, 0), (0, m + 1), (1, m + 1)]
  for (s, a) in inputs do
    let l? := RustLayout.fromSizeAlign? t s a
    let expr := s!"Layout::from_size_align({s}, {a})"
    out := out ++ check expr l?
    let some l := l? | continue
    out := out ++ s!"let x = get({expr});\n"
    out := out ++ check "Ok(x.pad_to_align())" (some l.padToAlign)
    for b in [0, 1, 3, 4, 32, m + 1, u] do
      out := out ++ check s!"x.align_to({b})" (l.alignTo? b)
    for n in [0, 1, 2, 3, m, u] do
      out := out ++ checkPair s!"x.repeat({n})" (l.repeat? n)
      out := out ++ check s!"x.repeat_packed({n})" (l.repeatPacked? n)
    for (z, b) in inputs do
      let some r := RustLayout.fromSizeAlign? t z b | continue
      out := out ++ s!"let y = get(Layout::from_size_align({z}, {b}));\n"
      out := out ++ checkPair "x.extend(y)" (l.extend? r)
      out := out ++ check "x.extend_packed(y)" (l.extendPacked? r)
  return out ++ "};\n"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for (triple, t) in [("i686-unknown-linux-gnu", Target.i386SysV),
      ("x86_64-unknown-linux-gnu", .x86_64SysV), ("x86_64-pc-windows-msvc", .win64)] do
    IO.FS.writeFile (dir ++ "/" ++ triple ++ ".rs") (rust t)
    IO.FS.writeFile (dir ++ "/" ++ triple ++ ".c") (c t)
