module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs

/-! The [V1 metadata enum](https://github.com/apache/arrow/blob/729a7689fd87572e6a14ad36f19cd579a8b8d9c5/cpp/src/arrow/ipc/feather.fbs#L69-L74)
has four codes. Omission means SECOND, whereas [IPC Time](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L256-L275)
defaults to MILLISECOND/32. The [V1 implementation](https://github.com/apache/arrow/blob/729a7689fd87572e6a14ad36f19cd579a8b8d9c5/cpp/src/arrow/ipc/feather.cc#L819-L828)
writes only Time32. Compare units after each format's own defaults. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy

open V1.Physical (PhysicalColumn)
open V2.Temporal.Time (TimeUnit Counts)
open V2.Temporal.Time.Mixed (Field Raw)

def ticks (xs : List (Option Int32)) : Counts := xs.map (Option.map Int32.toInt)

/-- Signed original words with the legacy bitmap applied before interpretation. -/
def words (input : KBytes) (a : V1.PrimitiveArray) (rows : Nat) : List (Option Int32) :=
  List.ofFn fun i : Fin rows =>
    if V1.Plain.validAt input a a.offset i.val then
      some (Int32.ofNat (input.read (a.offset + V1.Plain.bitmapLength a + 4 * i.val) 4))
    else none

/-- Additional logical check. The V1 physical reader does not enforce this. -/
def inRange (u : TimeUnit) (xs : List (Option Int32)) : Bool :=
  xs.all fun x => x.all fun v => decide (V2.Temporal.Time.InDay u v.toInt)

/-- Exact positional overlap. All fields are nullable. Time64, DATE64,
large UTF8, dictionaries and zones other than absent or UTC have no binding. -/
inductive Binds : PhysicalColumn → Field × Raw → Prop where
  | time {name u xs} : (u = .second ∨ u = .millisecond) →
      Binds ⟨name, .int32, .temporal (.time u.code) (xs.map (Option.map V1.Fixed.Scalar.int32))⟩
        (⟨name, .time u⟩, .time u (ticks xs))
  | day {name xs} : Binds (Date32.column name xs)
      (⟨name, .other (.date .day)⟩, .other (.days xs))
  | int32 {name} {xs : List (Option Int32)} :
      Binds ⟨name, .int32, .fixed (xs.map (Option.map V1.Fixed.Scalar.int32))⟩
        (⟨name, .other (.primitive .int32)⟩, .other (.mixed (.int32 xs)))
  | utf8 {name} {xs : List (Option String)} :
      Binds ⟨name, .utf8, .variable (xs.map (Option.map String.toByteArray))⟩
        (⟨name, .other (.primitive .utf8)⟩, .other (.mixed (.utf8 xs)))
  | timestamp {name u zone} {xs : List (Option Int64)} : (zone = none ∨ zone = some "UTC") →
      Binds ⟨name, .int64, .temporal (.timestamp u.code (zone.getD ""))
        (xs.map (Option.map V1.Fixed.Scalar.int64))⟩
        (⟨name, .other (.timestamp u zone)⟩, .other (.mixed (.timestamp (xs.map (Option.map Int64.toInt)))))

/-- V1 has a single row extent, including for a zero-width table. -/
def batch (rows : Nat) (ps : List (Field × Raw)) : V2.Temporal.Time.Mixed.File.Batch :=
  ⟨rows, ps.map Prod.snd⟩

/-- Interpret the ordered result of the physical V1 reader in the shared Scan. -/
def Observed (rows : Nat) (cols : List PhysicalColumn) (x : Observation) : Prop :=
  ∃ ps, List.Forall₂ Binds cols ps ∧ Represents (ps.map Prod.fst) [batch rows ps] x

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
