module

public meta import Silmaril.Apps.Sqlar.Handoff
public meta import Silmaril.Formats.Sqlite.Sqlar.Native.Image

/-! Offline comparison of disposable captures on the common supported
domain. The driver never consults Native.read? during extraction. -/

open Silmaril.Apps.Sqlar Silmaril.Formats.Sqlite.Sqlar

private meta def snapshot (wire : ByteArray) : IO (ByteArray × ByteArray × ByteArray) := do
  let head := wire.extract 0 8
  let some (_, size) := Frames.envelope? head | throw (IO.userError "bad captured envelope")
  unless 8 + size ≤ wire.size do throw (IO.userError "short captured snapshot")
  return (head, wire.extract 8 (8 + size), wire.extract (8 + size) wire.size)

private meta def compare (base : System.FilePath) (db kind : String) (reference : Archive) :
    IO Unit := do
  let run := db ++ "-" ++ kind
  let dir := base / run
  let selector := if kind == "subset" then "folder/zip" else "folder"
  let .run c := parse ["ar", "-xvf", db, "-C", run ++ "/dest", selector]
    | throw (IO.userError "argument rejection")
  let (ah, ab, rest) ← snapshot (← IO.FS.readBinFile (dir / "wire"))
  let (sh, sb, record) ← snapshot rest
  let some [] := Frames.sources? c.input sh sb | throw (IO.userError "unexpected sources")
  let prepared := Handoff.prepare? c ah ab sh sb
  if kind == "raw" then
    let some fs := Frames.decode? ah ab | throw (IO.userError "expected well-framed rows")
    unless prepared.isNone && (fs.mapM Frames.Frame.archived).toOption.isNone && record.isEmpty do
      throw (IO.userError "expected inconsistent file refusal")
    return
  let some ⟨fs, a, p⟩ := prepared | throw (IO.userError "preparation failed")
  let chosen := a.filter (selected c.q)
  let visits := Receipt.schedule (Frames.cache fs) (p.write.map Member.name)
  unless visits.length == (if kind == "subset" then 3 else 9) &&
      Receipt.names fs == (a.map Member.name).toArray &&
      visits == Receipt.schedule (Handoff.cache a) (chosen.map Member.name) &&
      Receipt.check (Receipt.names fs) visits record &&
      ((effects p).compress ++ "\n").toUTF8 == (← IO.FS.readBinFile (dir / "packet")) &&
      stdout p == (← IO.FS.readBinFile (dir / "normal")) do
    throw (IO.userError "plan and captured process disagree")
  let same := kind != "both"
  unless decide (a.map Member.row = reference.map Member.row) == same &&
      decide (Native.projection a = Native.projection reference) == same do
    throw (IO.userError "unexpected five-column projection")
  let expected ← IO.ofExcept (plan c.q reference [])
  unless decide (p.write.map Member.content = expected.write.map Member.content) == same do
    throw (IO.userError "unexpected selected contents")
  if !same then
    let changed := (a.zip reference).filter fun (m, n) => decide (m.row ≠ n.row)
    unless a.length == reference.length && changed.map (·.1.name) == ["folder/binary"] do
      throw (IO.userError "wrong changed row")
  if kind == "subset" then
    unless (Receipt.names fs)[4]? == some "folder/zip" &&
        p.write.map Member.name == ["folder/zip"] do
      throw (IO.userError "expected original dictionary position")

public meta def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected capture directory")
  let dir := System.FilePath.mk path
  for db in ["pure.db", "mixed.db"] do
    let bytes ← IO.FS.readBinFile (dir / db)
    let some reference := Native.read? ⟨bytes⟩
      | throw (IO.userError s!"fixture outside native domain: {db}")
    for kind in ["full", "subset", "raw", "both"] do
      compare dir db kind reference
  IO.println "SQLAR offline handoff passed 8 comparisons"
