module

import Silmaril.Formats.Multipart.Jsonl.Defs
meta import Silmaril.Formats.Multipart.Jsonl.Defs
import Lean.Data.Json.Printer
meta import Lean.Data.Json.Printer

open Silmaril.Formats Silmaril.Formats.Multipart System

private def header := "module\n\n"

private def termList (terms : List String) (separator := ", ") : String :=
  "[" ++ String.intercalate separator terms ++ "]"

private def spanTerm (span : WireSpan) : String :=
  s!"⟨⟨{span.start.value}⟩, {span.length}⟩"

private def groupTerm (group : Group) : String :=
  s!"⟨{group.ordinal}, ⟨{group.firstItem.value}⟩, {group.itemCount}, {spanTerm group.wire}⟩"

private def unitsTerm (units : JsonWire.Units) : String :=
  termList (units.map fun u => toString u.toNat)

private def astTerm : {i : JsonIx} → JsonWire.Syn JsonWire.Decimal i → String
  | _, .scalar none => ".scalar none"
  | _, .scalar (some (.bool b)) => s!".scalar (some (.bool {b}))"
  | _, .scalar (some (.string s)) => s!".scalar (some (.string {unitsTerm s}))"
  | _, .scalar (some (.number d)) =>
    s!".scalar (some (.number ⟨{d.negative}, {d.coefficient}, {d.exponent}⟩))"
  | _, .list xs => s!".list ({astTerm xs})"
  | _, .map xs => s!".map ({astTerm xs})"
  | _, .nil => ".nil"
  | _, .cons v vs => s!".cons ({astTerm v}) ({astTerm vs})"
  | _, .objNil => ".objNil"
  | _, .objCons k v vs => s!".objCons {unitsTerm k} ({astTerm v}) ({astTerm vs})"

private def recordTerm (r : Jsonl.Record) : String :=
  s!"⟨⟨{r.item.value}⟩, {spanTerm r.text}, {r.hasLf}, {astTerm r.value}⟩"

private def pageName (group : Group) : String := s!"Page{group.ordinal}"

private def pageSource (root : String) (group : Group) (wire : List UInt8)
    (records : List Jsonl.Record) : String :=
  let ns := s!"{root}.{pageName group}"
  let wireTerm := termList (wire.map fun b => toString b.toNat)
  let recordTerms := termList (records.map recordTerm) ",\n    "
  header ++ s!"public import Silmaril.Formats.Multipart.Jsonl.Defs

@[expose] public section
namespace {ns}

open Silmaril.Formats.Multipart

def page : Jsonl.Page where
  group := {groupTerm group}
  wire := {wireTerm}
  records := {recordTerms}
  wireSize := rfl
  recordCount := rfl
  decoded := by rfl

end {ns}
"

private def versionTerm (v : VersionedName) : String :=
  s!"⟨{v.name.quote}, {v.version}⟩"

private def indexSource (root source : String) (size : Nat) (limits : Limits)
    (groups : List Group) : String :=
  let entries := termList (groups.map fun g => s!"⟨{groupTerm g}, `{root}.{pageName g}⟩") ",\n    "
  header ++ s!"public import Silmaril.Formats.Multipart.Defs

@[expose] public section
namespace {root}

open Silmaril.Formats.Multipart

def manifest : Manifest where
  schema := schemaV1
  root := `{root}
  format := {versionTerm Jsonl.formatV1}
  parser := {versionTerm Jsonl.parserV1}
  source := ⟨{source.quote}, {size}, none⟩
  limits := ⟨{limits.maxItems}, {limits.maxWireBytes}⟩
  groups := {entries}

end {root}
"

private def concordanceSource (root source : String) (groups : List Group) : String :=
  let pages := groups.map pageName
  let imports := String.join (pages.map fun page => s!"public import {root}.{page}\n")
  let wires := termList (pages.map fun page => s!"{page}.page.wire") ",\n    "
  let refs := termList (pages.map fun page => s!"⟨{page}.page.group, `{root}.{page}⟩") ",\n    "
  header ++ s!"public import {root}.Index
{imports}public import Silmaril.Formats.Multipart.Jsonl.Defs
public import Silmaril.Data.IncludeBytes

@[expose] public section
namespace {root}

open Silmaril.Formats.Multipart

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def sourceBytes : List UInt8 := (include_bytes {source.quote} : ByteArray).data.toList

theorem sourceBytes_eq : sourceBytes = List.flatten {wires} := by rfl

theorem sourceLength_eq : sourceBytes.length = manifest.source.byteCount := rfl

theorem layout_eq : Jsonl.plan manifest.limits sourceBytes = .ok (manifest.groups.map (·.group)) :=
  by rfl

theorem groups_eq : manifest.groups = {refs} := rfl

theorem convention_eq : (manifest.format, manifest.parser) = (Jsonl.formatV1, Jsonl.parserV1) := rfl

end {root}
"

private def lakeConfig (root source : String) (groups : List Group) : String :=
  let source := (Lean.Json.renderString source).replace "\x7f" "\\u007f"
  let modules := groups.map fun group => s!"\"{root}.{pageName group}\""
  let globs := termList (s!"\"{root}.Index\"" :: modules) ",\n  "
  s!"name = \"{root}\"
enableArtifactCache = false

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = \"Pages\"
globs = {globs}

[[lean_lib]]
name = \"Concordance\"
globs = [\"{root}.Concordance\"]
needs = [\"sourceWire\"]

[[input_file]]
name = \"sourceWire\"
path = {source}
text = false
"

private def planError (limits : Limits) : PlanError → String
  | .zeroLimit => "MAX_ITEMS and MAX_WIRE_BYTES must both be positive"
  | .itemSize item size =>
    s!"item {item.value} occupies {size} wire bytes (including LF if present), " ++
      s!"exceeding MAX_WIRE_BYTES={limits.maxWireBytes}"

private def parseError (error : Jsonl.Error) : String :=
  let span := error.text
  s!"item {error.item.value} at text bytes [{span.start.value}, {span.stop.value}): {repr error.kind}"

/-- Emit one local JSONL source as a new tree of independently importable Lean pages. -/
public def main (args : List String) : IO Unit := do
  let [input, output, label, itemLimit, byteLimit] := args
    | throw (IO.userError "usage: FILE NEW_OUTPUT_DIR LABEL MAX_ITEMS MAX_WIRE_BYTES")
  unless !label.isEmpty && label.length ≤ 64 && label.toList.all Char.isAlphanum do
    throw (IO.userError "LABEL must be 1–64 ASCII letters or digits")
  let root := "Jsonl" ++ label
  let (some maxItems, some maxWireBytes) := (itemLimit.toNat?, byteLimit.toNat?)
    | throw (IO.userError "limits must be natural numbers")
  let limits : Limits := ⟨maxItems, maxWireBytes⟩
  let source ← IO.FS.realPath input
  unless (← source.metadata).type == .file do
    throw (IO.userError "FILE must be a regular file")
  let bytes ← IO.FS.readBinFile source
  let groups ← IO.ofExcept ((Jsonl.plan limits bytes.data.toList).mapError (planError limits))
  let pages ← groups.mapM fun group => do
    let wire := (bytes.extract group.wire.start.value group.wire.stop.value).data.toList
    let records ← IO.ofExcept ((Jsonl.parse group.firstItem group.wire.start wire).mapError parseError)
    pure (pageName group ++ ".lean", pageSource root group wire records)
  let out : FilePath := output
  IO.FS.createDir out
  try
    let dir := out / root
    IO.FS.createDir dir
    for (file, contents) in pages do
      IO.FS.writeFile (dir / file) contents
    IO.FS.writeFile (dir / "Index.lean") (indexSource root source.toString bytes.size limits groups)
    IO.FS.writeFile (dir / "Concordance.lean") (concordanceSource root source.toString groups)
    IO.FS.writeFile (out / "lakefile.toml") (lakeConfig root source.toString groups)
  catch error =>
    IO.FS.removeDirAll out
    throw error
