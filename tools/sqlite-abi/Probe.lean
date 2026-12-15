module

import Silmaril.Formats.Sqlite.ABI.Defs
meta import Silmaril.Formats.Sqlite.ABI.Defs

/-! Print a few layouts or emit compile-time assertions from the Lean model. -/

open Silmaril Silmaril.SqliteABI

private def headers : List PublicStruct :=
  [.file, .ioMethods, .vfs, .memMethods, .vtab, .indexInfo, .vtabCursor, .vtabModule,
   .indexConstraint, .indexOrderby, .indexConstraintUsage, .mutexMethods, .pcachePage,
   .pcacheMethods2, .pcacheMethods, .snapshot, .rtreeGeometry, .rtreeQueryInfo,
   .fts5ExtensionApi, .fts5PhraseIter, .fts5TokenizerV2, .fts5Tokenizer, .fts5Api]

private def handles : List Handle :=
  [.db, .mutex, .apiRoutines, .stmt, .value, .context, .blob, .str, .pcache, .backup,
   .fts5Context, .fts5Tokenizer]

private def aliases : List Alias :=
  [.int64, .uint64, .legacyInt64, .legacyUint64, .rtreeDbl, .filename, .callback,
   .syscallPtr, .destructorType, .fts5ExtensionFunction]

private def internals : List InternalStruct :=
  [.value, .context, .str, .backup, .funcDef, .vdbeOp, .walIndexHdr, .cellInfo, .hiddenIndexInfo]

private def unions : List InternalUnion := [.memValue, .p4, .funcLinks]

example (s : PublicStruct) : s ∈ headers := by cases s <;> decide
example (h : Handle) : h ∈ handles := by cases h <;> decide
example (a : Alias) : a ∈ aliases := by cases a <;> decide
example (s : InternalStruct) : s ∈ internals := by cases s <;> decide
example (u : InternalUnion) : u ∈ unions := by cases u <;> decide

private def scalarName : ScalarABI.CScalar → String
  | .char => "char"
  | .signedChar => "signed char"
  | .unsignedChar => "unsigned char"
  | .short => "short"
  | .unsignedShort => "unsigned short"
  | .int => "int"
  | .unsignedInt => "unsigned int"
  | .long => "long"
  | .unsignedLong => "unsigned long"
  | .longLong => "long long"
  | .unsignedLongLong => "unsigned long long"
  | .float => "float"
  | .double => "double"
  | .pointer => "void *"

private def atomName : Atom → String
  | .scalar k => scalarName k
  | .ptr name | .callback name => name

private def memberName : Member → String
  | .atom a => atomName a
  | .embedded u => u.cName
  | .array k n => s!"{scalarName k}[{n}]"
  | .flex a => s!"{atomName a}[]"

private def check (condition label : String) : IO Unit :=
  IO.println s!"_Static_assert({condition}, \"{label}\");"

private def shape (ty : String) (layout : Nat × Nat) : IO Unit := do
  check s!"sizeof({ty}) == {layout.1}" s!"sizeof {ty}"
  check s!"_Alignof({ty}) == {layout.2}" s!"alignof {ty}"

private def compatible (ty expected : String) : IO Unit :=
  check s!"__builtin_types_compatible_p({ty}, {expected})" s!"type of {ty}"

private def aggregate (r : Aggregate) : IO Unit := do
  let ty := r.cName
  shape ty (ABI.layout sysv r)
  let layout := r.layout sysv
  for i in List.finRange r.count do
    let (name, m) := r.member i
    let ref := s!"(({ty} *)0)->{name}"
    check s!"offsetof({ty}, {name}) == {layout.offset i}" s!"offset of {ty}.{name}"
    compatible s!"__typeof__({ref})" (memberName m)
    match m with
    | .flex a => shape s!"__typeof__({ref}[0])" (ABI.layout sysv a)
    | _ => shape s!"__typeof__({ref})" (layout.member i).toPair

private def headerChecks : IO Unit := do
  for s in headers do aggregate (.header s)
  for a in aliases do
    compatible a.cName (atomName a.atom)
    shape a.cName (ABI.layout sysv a)
  for h in handles do
    shape (atomName h.pointer) (ABI.layout sysv h.pointer)
    compatible h.cName s!"struct {h.cName}"
    -- A second definition would be a compile error if the header completed the tag.
    IO.println ("struct " ++ h.cName ++ " { int probe_only; };")

private def internalChecks : IO Unit := do
  compatible "Mem" "sqlite3_value"
  for s in internals do aggregate (.internal s)
  for u in unions do aggregate (.union u)

private def demo : IO Unit := do
  let rs : List Aggregate := [.header .file, .internal .value, .union .memValue]
  for r in rs do
    let l := r.layout sysv
    IO.println s!"{r.cName}  size {l.size}  align {l.alignment}"
    for i in List.finRange r.count do
      IO.println s!"  {(r.member i).1}  {l.offset i}"

public def main : List String → IO Unit
  | [] => demo
  | ["header"] => headerChecks
  | ["internal"] => internalChecks
  | _ => throw (IO.userError "expected no arguments, header or internal")
