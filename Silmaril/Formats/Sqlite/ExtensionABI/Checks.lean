module

public import Silmaril.Formats.Sqlite.ExtensionABI.Defs

/-! Emit the C assertions from the default inferred trees. -/

namespace Silmaril.SqliteABI.ExtensionABI.Checks

private def check (condition label : String) : IO Unit :=
  IO.println s!"_Static_assert({condition}, \"{label}\");"

private def shape (ty : String) (f : Layout) : IO Unit := do
  check s!"sizeof({ty}) == {f.size}" s!"sizeof {ty}"
  check s!"_Alignof({ty}) == {f.align}" s!"alignof {ty}"

/-- With PROBE_CDECL=1, a deliberate non-stock definition makes each annotated
function pointer incompatible with its stock type on x86-64 Linux. -/
private def callback (ty : String) (marked : Bool) (t : LayoutTree.Tree Atom) : IO Unit := do
  let .leaf (.callback signature) f := t
    | throw (IO.userError s!"expected callback {ty}")
  shape ty f
  let compatible := if marked then "!PROBE_CDECL" else "1"
  check s!"__builtin_types_compatible_p({ty}, {signature}) == {compatible}" s!"type of {ty}"

public def emit (v : Table) : IO Unit := do
  let b := v.build
  unless b.defines == ["SQLITE_THREADSAFE=1"] do throw (IO.userError "unexpected build")
  IO.println "#include \"sqlite3ext.h\""
  IO.println "#include <stddef.h>"
  IO.println "#if !defined(__linux__) || !defined(__x86_64__) || !defined(__LP64__)"
  IO.println "#error Expected Linux x86-64 LP64"
  IO.println "#endif"
  check s!"SQLITE_VERSION_NUMBER == {b.versionNumber} && SQLITE_THREADSAFE == 1" "build"
  check s!"__builtin_strcmp(SQLITE_VERSION, \"{b.version}\") == 0" "version"
  check s!"__builtin_strcmp(SQLITE_SOURCE_ID, \"{b.sourceId}\") == 0" "source ID"
  let .named entry ptr := treeOf Stable.sqlite3_loadext_entry
    | throw (IO.userError "expected named entry-point typedef")
  callback entry false ptr
  let .named ty (.record .struct false n members) := treeOf (Object v)
    | throw (IO.userError "expected named unpacked struct")
  let l := CLayout.aggregate .struct false (fun i => (members i).layout)
  shape ty l.field
  for i in List.finRange n do
    let .named name m := members i | throw (IO.userError "anonymous slot")
    check s!"offsetof({ty}, {name}) == {l.offset i}" s!"offset of {name}"
    callback s!"__typeof__((({ty} *)0)->{name})" (v.cdecl.contains name) m

end Silmaril.SqliteABI.ExtensionABI.Checks
