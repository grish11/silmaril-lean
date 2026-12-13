module

public import Silmaril.Apps.Sqlar.Replay
public import Silmaril.Formats.Compression.Bits.ByteFields

/-! The private snapshot pipe. All offsets and lengths count bytes. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.Frames
open Formats.Sqlite.Sqlar

def maxBody : Nat := 64 * 1024 * 1024
def maxHeader : Nat := 32768

/-- Two big-endian 32-bit integers. Check both before requesting the body. -/
def envelope? (head : ByteArray) : Option (Nat × Nat) :=
  if h : head.size = 8 then
    let count := Formats.Compression.be32Val head[0] head[1] head[2] head[3]
    let size := Formats.Compression.be32Val head[4] head[5] head[6] head[7]
    if count ≤ 1024 ∧ size ≤ maxBody then some (count, size) else none
  else none

structure Header where
  name : String
  mode : Nat
  mtime : Int
  size : Int
  tag : String
  target : Option String
  raw : Nat
  packed : Nat
  deriving Lean.FromJson, Lean.ToJson

def Header.bytes (h : Header) : ByteArray := (Lean.toJson h).compress.toUTF8

def Shape (h : Header) : Prop :=
  (h.tag = "blob" ∧ h.target = none ∧ h.size = h.raw ∧ h.raw ≤ 16777216) ∨
  (h.raw = 0 ∧ h.packed = 0 ∧
    ((h.tag = "text" ∧ h.target.isSome ∧ h.size = -1) ∨
     (h.tag = "null" ∧ h.target = none ∧ h.size = 0)))
  deriving Decidable

structure Frame where
  h : Header
  raw : ByteArray
  packed : ByteArray

def Frame.name (f : Frame) : String := f.h.name

def Frame.source (f : Frame) : Source :=
  let content := match f.h.target with
    | some t => .link t
    | none => if f.h.tag == "blob" then .file f.raw else .directory
  ⟨f.h.mode, f.h.mtime, content, f.packed⟩

def Frame.disk (compress : Bool) (f : Frame) : Except String Member :=
  fromDisk f.name f.h.mode f.h.mtime f.source.content f.packed compress

def Frame.archived (f : Frame) : Except String Member :=
  let data := match f.h.target with
    | some t => .text t
    | none => if f.h.tag == "blob" then .blob f.packed else .null
  admit ⟨f.name, f.h.mode, f.h.mtime, f.h.size, data⟩ f.source.content

/-- Check exact canonical JSON bytes after parsing. A decoder that silently
drops an unknown field or replaces an invalid character cannot pass this check. -/
def frame? (b : ByteArray) (pos : Nat) : Option (Frame × Nat) := do
  let lf ← b.findIdx? (· == 10) pos
  guard (pos ≤ lf ∧ lf - pos ≤ maxHeader ∧ b[lf]? = some 10)
  let line := b.extract pos lf
  let text ← String.fromUTF8? line
  let j ← (Lean.Json.parse text).toOption
  let h : Header ← (Lean.fromJson? j).toOption
  let mid := lf + 1 + h.raw
  let stop := mid + h.packed
  guard (Shape h ∧ stop ≤ b.size ∧ line = h.bytes)
  return (⟨h, b.extract (lf + 1) mid, b.extract mid stop⟩, stop)

def frames? (b : ByteArray) : Nat → Nat → Option (List Frame)
  | 0, pos => if pos = b.size then some [] else none
  | n+1, pos => do
    let (f, next) ← frame? b pos
    let tail ← frames? b n next
    return f :: tail

def decode? (head body : ByteArray) : Option (List Frame) := do
  let (count, size) ← envelope? head
  guard (body.size = size)
  let fs ← frames? body count 0
  guard ((fs.map Frame.name).Nodup ∧ (fs.map fun f => f.h.raw).sum ≤ 16777216)
  return fs

/-- One root per operand in order. Only directory blocks can have descendants.
The host remains responsible for enumerating the actual children. -/
def roots : List String → List Frame → Bool
  | [], fs => fs.isEmpty
  | _ :: _, [] => false
  | k :: ks, f :: fs =>
    f.name == k && roots ks (if f.h.tag == "null" then
      fs.dropWhile (fun n => n.name.startsWith (k ++ "/")) else fs)

/-- Each requested root heads a contiguous block. No frame lies outside
these blocks. This says nothing about which children exist on disk. -/
inductive Blocks : List String → List Frame → Prop
  | done : Blocks [] []
  | next {k : String} {ks : List String} {f : Frame} {children rest : List Frame} :
      f.name = k → (∀ n ∈ children, f.h.tag = "null" ∧ n.name.startsWith (k ++ "/")) →
      Blocks ks rest → Blocks (k :: ks) (f :: (children ++ rest))

def sources? (i : Input) (head body : ByteArray) : Option Archive := do
  let fs ← decode? head body
  guard (roots i.sources fs)
  fs.mapM fun f => (f.disk i.compress).toOption

def cache (fs : List Frame) : Cache :=
  fun k => (fs.find? (fun f => f.name == k)).map Frame.source

/-- A contiguous partition of the complete body into canonical LF-terminated
headers and two exact, unescaped payloads. -/
def Span (b : ByteArray) (pos : Nat) (f : Frame) (stop : Nat) : Prop :=
  ∃ lf, pos ≤ lf ∧ lf - pos ≤ maxHeader ∧ b[lf]? = some 10 ∧
    b.extract pos lf = f.h.bytes ∧ Shape f.h ∧
    stop = lf + 1 + f.h.raw + f.h.packed ∧ stop ≤ b.size ∧
    f.raw = b.extract (lf + 1) (lf + 1 + f.h.raw) ∧
    f.packed = b.extract (lf + 1 + f.h.raw) stop

inductive Spans (b : ByteArray) : Nat → List Frame → Prop
  | done : Spans b b.size []
  | more {pos next : Nat} {f : Frame} {fs : List Frame} : Span b pos f next → Spans b next fs → Spans b pos (f :: fs)

/-- All bytes of the envelope and body are accounted for. -/
def Snapshot (head body : ByteArray) (fs : List Frame) : Prop :=
  (∃ h : head.size = 8,
    Formats.Compression.be32Val head[0] head[1] head[2] head[3] = fs.length ∧
    Formats.Compression.be32Val head[4] head[5] head[6] head[7] = body.size) ∧
  fs.length ≤ 1024 ∧ body.size ≤ maxBody ∧ Spans body 0 fs ∧
  (fs.map Frame.name).Nodup ∧ (fs.map fun f => f.h.raw).sum ≤ 16777216

end Silmaril.Apps.Sqlar.Frames
