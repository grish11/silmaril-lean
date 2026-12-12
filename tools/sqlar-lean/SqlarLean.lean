module

import Lean.Data.Json
import Silmaril.Apps.Sqlar.Receipt
import Silmaril.Formats.Sqlite.Sqlar.Native.Image

open Silmaril.Formats.Sqlite.Sqlar
open Silmaril.Apps.Sqlar
open Lean (Json toJson)

private def readBytes (pipe : IO.FS.Handle) (size : Nat) (kind := "payload") : IO ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < size do
    let chunk ← pipe.read (size - buf.size).toUSize
    if chunk.isEmpty then throw (IO.userError s!"truncated {kind}")
    buf := buf ++ chunk
  return buf

private def snapshot (pipe : IO.FS.Handle) : IO (ByteArray × ByteArray) := do
  let head ← readBytes pipe 8
  let some (_, size) := Frames.envelope? head
    | throw (IO.userError "invalid snapshot envelope")
  return (head, ← readBytes pipe size)

private def archiveSnapshot (pipe : IO.FS.Handle) : IO (List Frames.Frame × Archive) := do
  let (head, body) ← snapshot pipe
  let some rows := Frames.decode? head body
    | throw (IO.userError "invalid archive snapshot")
  return (rows, ← IO.ofExcept (rows.mapM Frames.Frame.archived))

private def send (pipe : IO.FS.Handle) (j : Json) : IO Unit := do
  pipe.putStrLn j.compress
  pipe.flush

private def emit (bytes : ByteArray) : IO UInt32 := do
  let out ← IO.getStdout
  out.write bytes
  out.flush
  return 0

private def execute (q : Request) (input : Input) : IO UInt32 := do
  unless input.sources.all relative do throw (IO.userError "unsafe source operand")
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", "-S", "-X", "utf8", "-c", include_str "adapter.py"],
    stdin := .piped, stdout := .piped }
  let exchange : IO (Option Plan) := do
    send child.stdin (toJson input)
    let (frames, a) ← archiveSnapshot child.stdout
    let (head, body) ← snapshot child.stdout
    let some disk := Frames.sources? input head body
      | throw (IO.userError "invalid source snapshot")
    let p ← IO.ofExcept (plan q a disk)
    send child.stdin (effects p)
    if input.confirm then
      let (_, seen) ← archiveSnapshot child.stdout
      let reply := answer a p seen
      child.stdin.putStrLn reply
      child.stdin.flush
      if reply != "commit" then
        return none
    unless p.write.isEmpty do
      let visits := Receipt.schedule (Frames.cache frames) (p.write.map Member.name)
      let record ← readBytes child.stdout (Receipt.extent visits) "extraction completion record"
      unless Receipt.check (Receipt.names frames) visits record do
        throw (IO.userError "invalid extraction completion record")
    unless (← child.stdout.read 1).isEmpty do
      throw (IO.userError "unexpected trailing interpreter output")
    return some p
  let result ← try exchange
  catch err =>
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait
    throw err
  -- After a flushed abort, let the helper close its uncommitted SQLite
  -- connection and exit. Only this wait reaps a completed exchange.
  let code ← child.wait
  let some p := result | throw (IO.userError "edit readback mismatch")
  let some bytes := completedOutput? p code
    | throw (IO.userError "effect interpreter failed")
  emit bytes

private def rejectSidecars (archive : String) : IO Unit := do
  for suffix in ["-journal", "-wal", "-shm"] do
    let sidecar := System.FilePath.mk (archive ++ suffix)
    try
      discard sidecar.symlinkMetadata
      throw (IO.userError "SQLite sidecar present")
    catch
      | .noFileOrDirectory .. => pure ()
      | e => throw e

/-- The caller owns a stable, clean main image. No SQL connection, subprocess
or effect interpreter is used on this path. -/
private def nativeList (q : Request) (archive : String) : IO UInt32 := do
  let path := System.FilePath.mk archive
  rejectSidecars archive
  let info ← path.symlinkMetadata
  unless info.type == .file && info.numLinks == 1 && info.byteSize.toNat ≤ Native.maxImage do
    throw (IO.userError "expected a bounded regular unaliased database")
  let bytes ← IO.FS.withFile path .read fun f => f.read (info.byteSize.toNat + 1).toUSize
  rejectSidecars archive
  unless bytes.size == info.byteSize.toNat do throw (IO.userError "snapshot size changed")
  let some a := Native.read? ⟨bytes⟩
    | throw (IO.userError "invalid or unsupported native SQLAR image")
  let p ← IO.ofExcept (plan q a [])
  emit (stdout p)

public def main (argv : List String) : IO UInt32 := do
  try
    -- Lean's argv strings alone cannot certify the original POSIX byte encoding.
    unless (String.fromUTF8? (← IO.FS.readBinFile "/proc/self/cmdline")).isSome do
      throw (IO.userError "expected UTF-8 arguments")
    match parse argv with
    | .stop text code =>
      Silmaril.Cli.Host.io.emit text
      return code
    | .run c =>
      if c.native then nativeList c.q c.archive else execute c.q c.input
  catch err =>
    IO.eprintln s!"sqlar-lean: {err}"
    return 1
