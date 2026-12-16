module

import Silmaril.Elf.CAbi.Header.Reflect.Thms
meta import Silmaril.Elf.CAbi.Header.Reflect.Thms
import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms
meta import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms

/-! Read the main headers only. Print C11 assertions for the local <elf.h>. -/

open Silmaril Elf.CAbi.Header

private def prefixBytes (path : String) (n : Nat) : IO ByteArray := do
  let f ← IO.FS.Handle.mk path .read
  let b ← f.read n.toUSize
  unless b.size == n do throw (IO.userError s!"short header in {path}")
  return b

private def checkElf (obj lib : String) : IO Unit := do
  let b ← prefixBytes obj 52
  unless probe? b == some ⟨.elf32, .little⟩ do throw (IO.userError "expected ELF32 LE")
  let l := (Field.record UInt32).defaultLayout
  unless readHalf b (l.offset Field.e_type.position) == some ET_REL &&
      readHalf b (l.offset Field.e_ehsize.position) == some 52 do
    throw (IO.userError "expected a 52-byte relocatable header")

  let b ← prefixBytes lib 64
  unless probe? b == some ⟨.elf64, .little⟩ do throw (IO.userError "expected ELF64 LE")
  let some h := parseLE b | throw (IO.userError "cannot read ELF64 header")
  let entry : UInt64 := h.getField .e_entry
  let offset : UInt64 := h.getField .e_phoff
  let kind : UInt16 := h.getField .e_type
  let l := (Field.record UInt64).defaultLayout
  unless kind.toBitVec == ET_DYN && h.e_machine == EM_X86_64 &&
      readWide b (l.offset Field.e_entry.position) == some entry.toBitVec &&
      readWide b (l.offset Field.e_phoff.position) == some offset.toBitVec &&
      (Shaped.elf64 h).bytes == b do
    throw (IO.userError "ELF64 shared library header mismatch")

open Formats.Sqlite.File.Header in
private def checkDatabase (path : String) : IO Unit := do
  let b ← prefixBytes path 100
  let some h := (Raw.decode? b).bind Raw.validate? | throw (IO.userError "invalid SQLite header")
  let l := Raw.Field.record.defaultLayout
  for f in Raw.Field.all do
    let s := (l.row f.position).span
    let bytes : Vector UInt8 f.width := h.slot f
    unless bytes.toArray == (b.extract s.start s.stop).data do
      throw (IO.userError s!"SQLite slot mismatch at {f.label}")
  unless h.raw.value .pageSize == 1 && h.header.pageSize == 65536 &&
      h.raw.value .userVersion == 0x01020304 do
    throw (IO.userError "SQLite test database values differ")

private def emit (name : String) (l : CLayout.Layout 14) : IO Unit := do
  IO.println s!"_Static_assert(sizeof({name}) == {l.size}, \"size\");"
  IO.println s!"_Static_assert(_Alignof({name}) == {l.alignment}, \"alignment\");"
  for f in Field.all do
    let s := (l.row f.position).span
    IO.println s!"_Static_assert(offsetof({name}, {f.label}) == {s.start}, \"offset\");"
    IO.println s!"_Static_assert(sizeof((({name} *)0)->{f.label}) == {s.length}, \"width\");"

public def main (args : List String) : IO Unit := do
  let [obj, lib, db] := args | throw (IO.userError "expected ELF32 object, ELF64 library, database")
  checkElf obj lib
  checkDatabase db
  IO.println "#include <stddef.h>\n#include <elf.h>"
  emit "Elf32_Ehdr" (Field.record UInt32).defaultLayout
  emit "Elf64_Ehdr" (Field.record UInt64).defaultLayout
