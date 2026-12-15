module

import Silmaril.Formats.Sqlite.ABI.Layout.Defs

/-! Print a few layouts or emit compile-time assertions from the Lean model. -/

namespace Silmaril.SqliteABI.Checks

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

open LayoutTree (Tree)

private def memberName : Tree Atom → IO String
  | .leaf a _ => pure (atomName a)
  | .named name _ => pure name
  | .array (.leaf a _) 0 => pure s!"{atomName a}[]"
  | .array (.leaf a _) n => pure s!"{atomName a}[{n}]"
  | _ => throw (IO.userError "unexpected member tree")

private def check (condition label : String) : IO Unit :=
  IO.println s!"_Static_assert({condition}, \"{label}\");"

private def shape (ty : String) (layout : Nat × Nat) : IO Unit := do
  check s!"sizeof({ty}) == {layout.1}" s!"sizeof {ty}"
  check s!"_Alignof({ty}) == {layout.2}" s!"alignof {ty}"

private def compatible (ty expected : String) : IO Unit :=
  check s!"__builtin_types_compatible_p({ty}, {expected})" s!"type of {ty}"

/-- All asserted geometry and field identities come from the inferred tree. -/
private def aggregate (t : Tree Atom) : IO Unit := do
  let .named ty (.record kind packed n members) := t
    | throw (IO.userError "expected a named SQLite record")
  let layout := CLayout.aggregate kind packed fun i => (members i).layout
  shape ty t.layout.toPair
  for i in List.finRange n do
    let .named name m := members i
      | throw (IO.userError s!"unnamed member of {ty}")
    let ref := s!"(({ty} *)0)->{name}"
    check s!"offsetof({ty}, {name}) == {layout.offset i}" s!"offset of {ty}.{name}"
    compatible s!"__typeof__({ref})" (← memberName m)
    match m with
    | .array elem 0 => shape s!"__typeof__({ref}[0])" elem.layout.toPair
    | _ => shape s!"__typeof__({ref})" m.layout.toPair

public def headerChecks : IO Unit := do
  for s in headers do aggregate (treeOf (Stable.Struct s))
  for a in aliases do
    let .named name (.leaf atom f) := treeOf (Stable.Typedef a)
      | throw (IO.userError "expected a named typedef")
    compatible name (atomName atom)
    shape name f.toPair
  for h in handles do
    let .leaf atom f := treeOf (Stable.Pointer h)
      | throw (IO.userError "expected a handle pointer")
    shape (atomName atom) f.toPair
    compatible h.cName s!"struct {h.cName}"
    -- A second definition would be a compile error if the header completed the tag.
    IO.println ("struct " ++ h.cName ++ " { int probe_only; };")

private def privateChecks (previous : Bool) : IO Unit := do
  compatible "Mem" "sqlite3_value"
  for s in internals do
    match previous, s with
    | true, .backup => aggregate (treeOf (Object V35300.Variant.backup))
    | true, .vdbeOp => aggregate (treeOf (Object V35300.Variant.vdbeOp))
    | _, _ => aggregate (treeOf (V35401.Struct s))
  for u in unions do
    match previous, u with
    | true, .p4 => aggregate (treeOf (Object V35300.Variant.p4))
    | _, _ => aggregate (treeOf (V35401.Union u))

public def internalChecks : IO Unit := privateChecks false

public def releaseChecks (previous internal : Bool) : IO Unit := do
  let b := if previous then V35300.build else V35401.build
  unless b.defines == ["SQLITE_THREADSAFE=1"] do throw (IO.userError "unsupported defines")
  check (s!"SQLITE_VERSION_NUMBER == {b.versionNumber} && SQLITE_THREADSAFE == 1" ++
    s!" && __builtin_strcmp(SQLITE_VERSION, \"{b.version}\") == 0" ++
    s!" && __builtin_strcmp(SQLITE_SOURCE_ID, \"{b.sourceId}\") == 0") "profile"
  if internal then privateChecks previous else headerChecks

public def demo : IO Unit := do
  let rs : List Aggregate := [.header .file, .internal .value, .union .memValue]
  for r in rs do
    let l := r.layout sysv
    IO.println s!"{r.cName}  size {l.size}  align {l.alignment}"
    for i in List.finRange r.count do
      IO.println s!"  {(r.member i).1}  {l.offset i}"

end Silmaril.SqliteABI.Checks
