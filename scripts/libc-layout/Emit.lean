module

import Silmaril.Prelude.LibC.Defs
import Silmaril.Prelude.LayoutTree.Traversal.Defs
meta import Silmaril.Prelude.LibC.Defs
meta import Silmaril.Prelude.LayoutTree.Traversal.Defs

/-! Emit a native C probe on stdout and the corresponding Lean observations
to the given file. C obtains the libc declarations from the installed headers. -/

open Silmaril Silmaril.LibC
open Silmaril.ScalarABI (CScalar Target)
open Silmaril.LayoutTree (Tree)
open Silmaril.CLayout (Record Ty HasType)

private def observe (out : IO.FS.Handle) (expr : String) (value : Nat) : IO Unit := do
  IO.println s!"printf(\"{expr} = %zu\\n\", {expr});"
  out.putStrLn s!"{expr} = {value}"

private def geometry (out : IO.FS.Handle) (name : String) (f : Layout) : IO Unit := do
  observe out s!"sizeof({name})" f.size
  observe out s!"_Alignof({name})" f.align

-- Equal storage can mask an incorrect typedef rank or signedness.
private def checkType (name : String) (ty : Tree CScalar) : IO Unit := do
  let c ← match ty with
    | .named tag _ => pure tag
    | .leaf .short _ => pure "short"
    | .leaf .int _ => pure "int"
    | .leaf .unsignedInt _ => pure "unsigned int"
    | .leaf .long _ => pure "long"
    | .leaf .unsignedLong _ => pure "unsigned long"
    | .leaf .pointer _ => pure "void *"
    | _ => throw (IO.userError s!"unhandled rank for {name}")
  IO.println s!"_Static_assert(__builtin_types_compatible_p({name}, {c}), \"{name}\");"

private def aliasProbe (out : IO.FS.Handle) (name : String) (T : Type)
    [HasLayout T] [HasLayoutTree T CScalar] : IO Unit := do
  geometry out name (layoutOf T)
  checkType name (treeOf T)

private def recordProbe (out : IO.FS.Handle) (tree : Tree CScalar) (storage : Layout)
    (header : Bool := false) : IO Unit := do
  let .named name (.record k p n ms) := tree | throw (IO.userError "expected named record")
  geometry out name storage
  let l := CLayout.aggregate k p fun i => (ms i).layout
  for i in List.finRange n do
    let .named member child := ms i | throw (IO.userError s!"unnamed member of {name}")
    observe out s!"offsetof({name}, {member})" (l.offset i)
    let expr := s!"(({name} *)0)->{member}"
    observe out s!"sizeof({expr})" (l.member i).size
    if header then checkType s!"__typeof__({expr})" child

private def headerRecord (out : IO.FS.Handle) (T : Type)
    [HasLayout T] [HasLayoutTree T CScalar] : IO Unit :=
  recordProbe out (treeOf T) (layoutOf T) true

private def generated (out : IO.FS.Handle) (name : String) {n : Nat}
    (r : Record CScalar n) (names : Vector String n) : IO Unit :=
  let t := (LayoutTree.resolve Target.x86_64SysV r.ty).label (labels names)
  recordProbe out (.named name t) r.defaultLayout.field

private def headers (out : IO.FS.Handle) : IO Unit := do
  aliasProbe out "size_t" SizeT
  aliasProbe out "ssize_t" SSizeT
  aliasProbe out "ptrdiff_t" PtrdiffT
  aliasProbe out "intptr_t" IntptrT
  aliasProbe out "uintptr_t" UintptrT
  aliasProbe out "off_t" OffT
  aliasProbe out "time_t" TimeT
  aliasProbe out "clock_t" ClockT
  aliasProbe out "suseconds_t" SusecondsT
  aliasProbe out "pid_t" PidT
  aliasProbe out "uid_t" UidT
  aliasProbe out "gid_t" GidT
  aliasProbe out "mode_t" ModeT
  aliasProbe out "socklen_t" SocklenT
  aliasProbe out "nfds_t" NfdsT
  geometry out "FILE *" (layoutOf FilePtr)
  headerRecord out Timespec
  headerRecord out Timeval
  headerRecord out Itimerspec
  headerRecord out Itimerval
  headerRecord out Iovec
  headerRecord out Pollfd
  headerRecord out Sigval
  for (expr, tree) in [("offsetof(struct itimerspec, it_value.tv_nsec)", treeOf Itimerspec),
                       ("offsetof(struct itimerval, it_value.tv_usec)", treeOf Itimerval)] do
    let some leaf := tree.leafAt? [1, 1] | throw (IO.userError s!"missing field for {expr}")
    observe out expr leaf.offset

private def options : List (String × Ty CScalar) :=
  [("char", .leaf .char), ("short", .leaf .short), ("double", .leaf .double),
   ("Bytes9", .array (.leaf .unsignedChar) 9), ("struct pollfd", HasType.ty Pollfd),
   ("union sigval", HasType.ty Sigval), ("struct timespec", HasType.ty Timespec)]

private def packing (packed : Bool) : String :=
  if packed then " __attribute__((packed))" else ""

private def combinations (out : IO.FS.Handle) : IO Unit := do
  IO.println "typedef unsigned char Bytes9[9];"
  for (a, x) in options do
    for (b, y) in options do
      for (kind, k) in [("struct", CLayout.Kind.struct), ("union", .union)] do
        for packed in [false, true] do
          let name := (s!"{kind}_{packed}_{a}_{b}").replace " " "_"
          IO.println ("typedef " ++ kind ++ packing packed ++ " { " ++
            a ++ " x; " ++ b ++ " y; } " ++ name ++ ";")
          let r : Record CScalar 2 := ⟨k, packed, fun i => if i = 0 then x else y⟩
          generated out name r #v["x", "y"]
          -- Vary outer packing independently, preserving the inner array stride.
          for dense in [false, true] do
            let w := s!"outer_{dense}_{name}"
            IO.println ("typedef struct" ++ packing dense ++ " { char tag; " ++
              name ++ " items[2]; short end; } " ++ w ++ ";")
            let outer : Record CScalar 3 := ⟨.struct, dense, fun i => match i.val with
              | 0 => .leaf .char
              | 1 => .array r.ty 2
              | _ => .leaf .short⟩
            generated out w outer #v["tag", "items", "end"]
            let base := outer.defaultLayout.offset 1 + r.defaultLayout.size
            observe out s!"offsetof({w}, items[1].x)" (base + r.defaultLayout.offset 0)
            observe out s!"offsetof({w}, items[1].y)" (base + r.defaultLayout.offset 1)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output path for Lean observations")
  IO.println "#define _POSIX_C_SOURCE 200809L"
  for h in ["stddef.h", "stdint.h", "stdio.h", "time.h", "signal.h", "poll.h",
            "sys/types.h", "sys/time.h", "sys/uio.h", "sys/socket.h"] do
    IO.println s!"#include <{h}>"
  IO.println "#if !defined(__linux__) || !defined(__x86_64__) || !defined(__LP64__) || !defined(__GLIBC__)"
  IO.println "#error expected x86-64 Linux LP64 with glibc"
  IO.println "#endif"
  IO.println "int main(void) {"
  IO.FS.withFile path .write fun out => do
    headers out
    combinations out
  IO.println "return 0; }"
