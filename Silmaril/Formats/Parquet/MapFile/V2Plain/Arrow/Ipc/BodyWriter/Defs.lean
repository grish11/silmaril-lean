module

public import Silmaril.Formats.Feather.V2.MapInt32.Reader.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

/-! One physical Map body. A null parent stores no entries. Visible
pairs are kept in order, including duplicates. No IPC framing. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter

open Feather.V2.MapInt32 (Row Entry Layout)
open Arrow.Writer (emitBitmap emitWords packBuffers padding)

def entries (rs : List Row) : List Entry := rs.flatMap (·.getD [])
/-- Exclusive endpoint after the first i parents. -/
def endpoint (rs : List Row) (i : Nat) := (entries (rs.take i)).length

def offsets (rs : List Row) :=
  Arrow.RecursiveSchema.Batch.Writer.listOffsets (rs.map fun r => (r.getD []).length)

def keyWord (x : Entry) := x.1.toUInt32.toNat
def valueWord (x : Entry) := (x.2.getD 0).toUInt32.toNat

/-- Empty validity descriptors for the required Struct and key.
Every value gets a word, zero if masked. -/
def pieces (rs : List Row) : List KBytes :=
  let xs := entries rs
  [emitBitmap rs, emitWords 4 (offsets rs), .empty, .empty,
    emitWords 4 (xs.map keyWord), emitBitmap (xs.map Prod.snd), emitWords 4 (xs.map valueWord)]

def body (rs : List Row) : KBytes := (packBuffers 0 (pieces rs)).2

def bitmapSize (n : Nat) := (n + 7) / 8
def padded (n : Nat) := n + padding n

/-- Preflight size uses natural numbers before any narrowing. -/
def size (n m : Nat) :=
  padded (bitmapSize n) + padded (4 * (n + 1)) + padded (4 * m) +
    padded (bitmapSize m) + padded (4 * m)

def layout (rs : List Row) : Layout :=
  let n := rs.length
  let xs := entries rs
  let m := xs.length
  let a := padded (bitmapSize n)
  let b := a + padded (4 * (n + 1))
  let c := b + padded (4 * m)
  let d := c + padded (bitmapSize m)
  ⟨⟨n, rs.countP Option.isNone⟩, ⟨m, 0⟩, ⟨m, 0⟩, ⟨m, xs.countP (fun x => x.2.isNone)⟩,
    ⟨0, bitmapSize n⟩, ⟨a, 4 * (n + 1)⟩, ⟨b, 0⟩, ⟨b, 0⟩,
    ⟨b, 4 * m⟩, ⟨c, bitmapSize m⟩, ⟨d, 4 * m⟩⟩

/-- Caps apply to this body only. No aggregate stream counters. -/
structure Limits where
  rows : Nat
  entries : Nat
  bytes : Nat

def Fits (l : Limits) (n m : Nat) : Prop :=
  n < 2^63 ∧ m < 2^31 ∧ size n m < 2^63 ∧
    n ≤ l.rows ∧ m ≤ l.entries ∧ size n m ≤ l.bytes

inductive Refusal where
  | rowWidth | offsetWidth | bodyWidth | rowLimit | entryLimit | byteLimit
  deriving DecidableEq, Repr

def check (l : Limits) (n m : Nat) : Except Refusal Unit :=
  if 2^63 ≤ n then .error .rowWidth
  else if 2^31 ≤ m then .error .offsetWidth
  else if 2^63 ≤ size n m then .error .bodyWidth
  else if l.rows < n then .error .rowLimit
  else if l.entries < m then .error .entryLimit
  else if l.bytes < size n m then .error .byteLimit
  else .ok ()

def emit (l : Limits) (rs : List Row) : Except Refusal (Layout × KBytes) := do
  check l rs.length (entries rs).length
  return (layout rs, body rs)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter
