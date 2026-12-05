module

public import Silmaril.Process.Memory
public import Silmaril.Prelude.ByteVec.Defs
public import Init.Data.ByteArray.Lemmas

/-! # Fixed-width C ABI byte readers

This module supplies the small byte-oriented kernel used by later C ABI layouts. A
`Decoder` has one fixed byte width and may reject a value after the width check when
the selected profile does not admit it. The source adapters keep short input,
extra input, and rejected profile values as distinct outcomes.
-/

@[expose] public section

namespace Silmaril.Elf.CAbi.Parsing

open Silmaril

/-- A source extent, availability, or profile failure. -/
inductive Error where
  | tooShort (available required : Nat)
  | tooLong (available required : Nat)
  | invalid
  | memoryUnavailable
  deriving DecidableEq, Repr

/-- A total fixed-width decoder with optional profile validation. -/
structure Decoder (α : Type) where
  width : Nat
  decode : ByteVec width → Option α

namespace Decoder

/-- The unsigned little-endian natural represented by exactly `width` bytes. -/
def natLE (width : Nat) : Decoder Nat where
  width := width
  decode := fun bytes => some bytes.toNat

/-- Apply a partial validation or transformation after a successful decode. -/
def map? {α β : Type} (d : Decoder α) (validate : α → Option β) : Decoder β where
  width := d.width
  decode bytes := (d.decode bytes).bind validate

/-- Run the decoder on bytes already known to have its exact width. -/
def apply {α : Type} (d : Decoder α) (bytes : ByteVec d.width) : Except Error α :=
  match d.decode bytes with
  | some value => .ok value
  | none => .error .invalid

/-- Decode a list only when its length is exactly the decoder width. -/
def exactList {α : Type} (d : Decoder α) (input : List UInt8) : Except Error α :=
  if h : input.length = d.width then
    apply d (ByteVec.ofListLE input h)
  else if input.length < d.width then
    .error (.tooShort input.length d.width)
  else
    .error (.tooLong input.length d.width)

/-- Decode a byte array only when its size is exactly the decoder width. -/
def exactByteArray {α : Type} (d : Decoder α) (input : ByteArray) : Except Error α :=
  if h : input.size = d.width then
    apply d (ByteVec.ofByteArray d.width input h)
  else if input.size < d.width then
    .error (.tooShort input.size d.width)
  else
    .error (.tooLong input.size d.width)

/-- Decode a byte vector only when its dependent width is exact. -/
def exactVec {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n) : Except Error α :=
  if h : n = d.width then
    apply d (ByteVec.castWidth h input)
  else if n < d.width then
    .error (.tooShort n d.width)
  else
    .error (.tooLong n d.width)

/-- Decode a packed byte string only when its dependent width is exact. -/
def exactPacked {α : Type} (d : Decoder α) (input : PackedBytes) : Except Error α :=
  exactVec d input.value

/-- Decode a prefix of a list and return the untouched suffix. -/
def decodePrefixList {α : Type} (d : Decoder α) (input : List UInt8) :
    Except Error (α × List UInt8) :=
  if h : d.width ≤ input.length then
    let headBytes := input.take d.width
    let tailBytes := input.drop d.width
    have headLength : headBytes.length = d.width := by
      dsimp [headBytes]
      rw [List.length_take, Nat.min_eq_left h]
    match d.decode (ByteVec.ofListLE headBytes headLength) with
    | some value => .ok (value, tailBytes)
    | none => .error .invalid
  else
    .error (.tooShort input.length d.width)

/-- Decode a prefix of a byte array and return the untouched suffix. -/
def decodePrefixByteArray {α : Type} (d : Decoder α) (input : ByteArray) :
    Except Error (α × ByteArray) :=
  if h : d.width ≤ input.size then
    let headBytes := input.extract 0 d.width
    let tailBytes := input.extract d.width input.size
    have headLength : headBytes.size = d.width := by
      simp [headBytes, ByteArray.size_extract, Nat.min_eq_left h]
    match d.decode (ByteVec.ofByteArray d.width headBytes headLength) with
    | some value => .ok (value, tailBytes)
    | none => .error .invalid
  else
    .error (.tooShort input.size d.width)

/-- Decode a vector prefix with direct dependent slices and return the vector suffix. -/
def decodePrefixVec {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n) :
    Except Error (α × ByteVec (n - d.width)) :=
  if h : d.width ≤ n then
    let first := ByteVec.slice input ⟨0, d.width⟩ (by
      simpa [Span.Relative.Fits] using h)
    let rest := ByteVec.slice input ⟨d.width, n - d.width⟩ (by
      simp only [Span.Relative.Fits]
      omega)
    match d.decode first with
    | some value => .ok (value, rest)
    | none => .error .invalid
  else
    .error (.tooShort n d.width)

/-- Decode a packed prefix with direct dependent slices and return the packed suffix. -/
def decodePrefixPacked {α : Type} (d : Decoder α) (input : PackedBytes) :
    Except Error (α × PackedBytes) :=
  (decodePrefixVec d input.value).map fun (value, rest) => (value, ByteVec.pack rest)

/-- Decode a fixed-size read through the process memory's permission and address checks. -/
def readMemory {α : Type} (d : Decoder α) (memory : Silmaril.Process.Memory) (address : Nat) :
    Except Error (α × Nat) :=
  match memory.readBytes address d.width with
  | none => .error .memoryUnavailable
  | some bytes =>
    match exactList d (bytes.map UInt8.ofBitVec) with
    | .ok value => .ok (value, d.width)
    | .error error => .error error

end Decoder

end Silmaril.Elf.CAbi.Parsing
