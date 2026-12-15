module

import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Thms
meta import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Thms

open Silmaril.Formats Silmaril.Formats.Sqlite
open Vacuum.SnapshotImage (decodeSupported)

/-- Exact trusted interpretations for the runnable snapshots and controls. -/
private def interp : Integrity.Interpretation
  | "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)" =>
      some (.table ⟨"t", 3, some 0, [1], [1], []⟩)
  | "CREATE TABLE u(id INTEGER PRIMARY KEY,y)" =>
      some (.table ⟨"u", 2, some 0, [], [], []⟩)
  | "CREATE TABLE \"VIRTUAL\"(\"WITHOUT ROWID\" INTEGER PRIMARY KEY, note BLOB, label TEXT)" =>
      some (.table ⟨"VIRTUAL", 3, some 0, [], [], []⟩)
  | "CREATE TABLE wr(id INTEGER PRIMARY KEY) WITHOUT ROWID" =>
      some (.table ⟨"wr", 1, none, [], [], []⟩)
  | "CREATE TABLE t(id INTEGER PRIMARY KEY, x BLOB)" => some (.table ⟨"t", 2, some 0, [], [], []⟩)
  | "CREATE TABLE t(v TEXT NOT NULL)" => some (.table ⟨"t", 1, none, [], [0], []⟩)
  | _ => none

open Vdbe

private def op (name : String) (p2 : Int := 0) : RawInstruction :=
  { opcode := .name name, p2 }

private def plain : RawProgram :=
  #[op "Init" 3, op "Vacuum", op "Halt", op "Goto" 1]

private def into (path : String) : RawProgram :=
  #[op "Init" 4, { op "String8" 1 with p4 := .text path },
    op "Vacuum" 1, op "Halt", op "Goto" 1]

private def originalChecks : IO Unit := do
  let dir := System.FilePath.mk "Silmaril/Formats/Sqlite"
  let source ← IO.FS.readBinFile (dir / "Integrity/Integrated/data/integrated.db")
  let run := Snapshot.run interp ⟨source⟩
  let .ok a := run plain | throw (IO.userError "plain")
  let .replace plan := a.effect | throw (IO.userError "expected replacement")
  let .ok before := decodeSupported ⟨source⟩ | throw (IO.userError "decode source")
  let .ok after := decodeSupported plan.bytes | throw (IO.userError "decode replacement")
  unless decide (Vacuum.InPlace.Transition before after) do
    throw (IO.userError "replacement header or observation")
  unless a.state.pc == 2 && a.effect.bytes.data != source do
    throw (IO.userError "replacement or halt pc")
  let .ok b := run (into "copy.db") | throw (IO.userError "literal INTO")
  let .into path _ _ _ _ := b.effect | throw (IO.userError "expected INTO")
  unless path == "copy.db" && b.state.pc == 3 do throw (IO.userError "filename or pc")
  let .ok intoResult := Vacuum.SnapshotImage.compactInto ⟨source⟩ | throw (IO.userError "main INTO slice")
  unless b.effect.bytes.data == intoResult.bytes.data do
    throw (IO.userError "snapshot INTO disagrees with the existing INTO slice")
  let v := op "Vacuum"
  for bad in [{v with p1 := 1}, {v with p2 := -1}, {v with p2 := 1},
      {v with p3 := 1}, {v with p4 := .text "x"}, {v with p5 := 1},
      {v with opcode := .identified 0 "Vacuum"}] do
    let .error .program := run (plain.set! 1 bad) | throw (IO.userError "operand")
  for p in [plain.set! 3 (op "Goto" 2), plain.set! 2 (op "Goto" 1),
      (into "x").set! 2 v, (into "x").set! 2 (op "Vacuum" 2), into "a\x00b"] do
    let .error .program := run p | throw (IO.userError "layout")
  let .error .state := run (into "") | throw (IO.userError "empty filename")
  let .error .schema := Snapshot.run (fun _ => none) ⟨source⟩ plain
    | throw (IO.userError "missing DDL")
  let implicitDb ← IO.FS.readBinFile (dir / "BTree/Rowid/data/rowid-page4096.db")
  let .error .schema := Snapshot.run interp ⟨implicitDb⟩ plain
    | throw (IO.userError "implicit rowid")
  let .error _ := Snapshot.run interp ⟨ByteArray.empty⟩ plain
    | throw (IO.userError "empty snapshot")

private def requireReserve (db : Vacuum.SnapshotImage.Supported) (reserve : Nat) : IO Unit := do
  let h := db.image.header
  unless h.pageSize == 512 && h.reserved == reserve do
    throw (IO.userError "page size or reserve changed")
  for n in [1:db.image.pageCount + 1] do
    let some page := db.image.page? n | throw (IO.userError "missing page")
    let some tail := page.sub? h.usableSize reserve | throw (IO.userError "missing reserve")
    unless tail.materialize.toList.all (· == 0) do
      throw (IO.userError "nonzero output reserve")

private def checkObservation (db : Vacuum.SnapshotImage.Supported) : IO Unit := do
  let o := db.observation
  unless o.encoding == .utf8 && o.userVersion == 123 && o.applicationId == 98765 &&
      o.cacheSize == 256 do throw (IO.userError "raw header observation")
  let [e] := o.objects | throw (IO.userError "catalog size")
  unless e.rowid == 1 && e.kind == "table" && e.name == "VIRTUAL" && e.tableName == "VIRTUAL" &&
      e.sql == some "CREATE TABLE \"VIRTUAL\"(\"WITHOUT ROWID\" INTEGER PRIMARY KEY, note BLOB, label TEXT)" do
    throw (IO.userError "catalog row identity")
  let some (.table [(a, x), (b, y)]) := e.contents? | throw (IO.userError "raw row shape")
  let first := Bytes.ofList [4, 0, 0x12, 0x17, 0, 0xea, 0xff, 102, 105, 114, 115, 116]
  let second := Bytes.ofList [4, 0, 0x12, 0x11, 1, 0, 0, 0xc3, 0xa9]
  unless a == -3 && b == 12 && x == first && y == second do
    throw (IO.userError "raw rowids or payloads")

private def observedModes (file : Bytes) (reserve : Nat) : IO Unit := do
  let before ← IO.ofExcept ((decodeSupported file).mapError reprStr)
  requireReserve before reserve
  checkObservation before
  for p in [plain, into "copy.db"] do
    let out ← IO.ofExcept ((Snapshot.run interp file p).mapError reprStr)
    let after ← IO.ofExcept ((decodeSupported out.effect.bytes).mapError reprStr)
    requireReserve after reserve
    unless before.observation == after.observation do
      throw (IO.userError "record bytes, encoding, header metadata or catalog changed")

-- This statement rules out replacing the raw proof by equality of normalized SQL values.
example {interp : Integrity.Interpretation} {source : Bytes} (e : Snapshot.Effect interp source) :
    ∃ before after : Vacuum.SnapshotImage.Supported,
      decodeSupported source = .ok before ∧ decodeSupported e.bytes = .ok after ∧
        after.observation = before.observation := e.preserved

private def reviewChecks (dir : System.FilePath) : IO Unit := do
  let read := fun (name : String) => Bytes.mk <$> IO.FS.readBinFile (dir / name)
  observedModes (← read "quoted.db") 0
  observedModes (← read "reserved.db") 32
  let bad ← read "bad-tail.db"
  let wide ← read "utf16.db"
  let other ← read "without-rowid.db"
  let indexed ← read "indexed.db"
  let freelist ← read "freelist.db"
  let ag ← read "mapped.db"
  let overflow ← read "overflow.db"
  let .ok overflowDb := decodeSupported overflow | throw (IO.userError "read overflow payload")
  let .ok overflowResult := Vacuum.SnapshotImage.compactInto overflow
    | throw (IO.userError "rebuild overflow payload")
  let .ok overflowAfter := decodeSupported overflowResult.bytes | throw (IO.userError "re-read overflow payload")
  unless overflowAfter.observation == overflowDb.observation do
    throw (IO.userError "raw overflow payload changed")
  let .ok wideDb := decodeSupported wide | throw (IO.userError "raw UTF-16 admission")
  unless wideDb.observation.encoding == .utf16le do throw (IO.userError "encoding witness")
  let .ok wideResult := Vacuum.SnapshotImage.compactInto wide
    | throw (IO.userError "raw UTF-16 rebuild")
  let .ok wideAfter := decodeSupported wideResult.bytes | throw (IO.userError "read rebuilt UTF-16")
  unless wideAfter.observation == wideDb.observation do
    throw (IO.userError "raw UTF-16 observation changed")
  let pretendAlias : Integrity.Interpretation := fun _ => some (.table ⟨"wr", 1, some 0, [], [], []⟩)
  for p in [plain, into "copy.db"] do
    let .error (.rebuild (.unsupported _)) := Snapshot.run interp bad p
      | throw (IO.userError "accepted invalid reserved tail")
    let .error .schema := Snapshot.run interp other p
      | throw (IO.userError "accepted physical WITHOUT ROWID table")
    let .error .schema := Snapshot.run pretendAlias other p
      | throw (IO.userError "interpretation bypassed physical rowid check")
    let .error .schema := Snapshot.run interp indexed p | throw (IO.userError "accepted index")
    let .error _ := Snapshot.run interp freelist p | throw (IO.userError "accepted source freelist")
    let .error (.rebuild (.unsupported _)) := Snapshot.run interp ag p
      | throw (IO.userError "accepted an auto-vacuum image")
    let .error _ := Snapshot.run interp wide p
      | throw (IO.userError "changed the integrated checker's UTF-8 scope")
  IO.println "snapshot raw observations, quoted identifiers, reserves and profile negatives passed"

public def main (args : List String) : IO Unit := do
  originalChecks
  match args with
  | [] => pure ()
  | [dir] => reviewChecks dir
  | _ => throw (IO.userError "expected at most one fixture directory")
