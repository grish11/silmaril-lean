module

public import Silmaril.Prelude.PackedNat.Log.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! # Read-only sparse disk images

A `Tree pageLog height` covers `2 ^ height` pages of `2 ^ pageLog` bytes each.
Each branch bisects its extent. A zero subtree takes one constructor at any height.
A data leaf stores one bounded little-endian `Nat` in the landed `PackedLog` family.
Generators can define and name those literals and the branches independently.

A `File` carries the logical byte length, which can end anywhere in the tree, including
inside a sector. Physical bytes beyond that length are ignored. Offsets are zero-based.
Sectors and aligned tiles take indices in units of their own width. A range takes a byte
offset and count. Clipped ranges stop at EOF. Padded ranges, bytes and aligned reads
supply zeros past EOF, including at offsets beyond tree capacity.
-/

@[expose] public section

namespace Silmaril.Machine.HDD

/-- A fixed `2 ^ pageLog`-byte little-endian leaf. For example a 512-byte sector
is a `Packed4096`, and can be declared with `PackedNat.ofNatLt` and a bound proof. -/
abbrev Sector (pageLog : Nat) := PackedLog pageLog

/-- The byte capacity of a subtree. -/
def capacity (pageLog height : Nat) : Nat := 2 ^ height * 2 ^ pageLog

/-- A complete binary page tree, with explicit sparse zero subtrees. -/
inductive Tree (pageLog : Nat) : Nat → Type where
  | zero {height : Nat} : Tree pageLog height
  | leaf (data : Sector pageLog) : Tree pageLog 0
  | branch {height : Nat} (left right : Tree pageLog height) : Tree pageLog (height + 1)

namespace Tree

variable {pageLog height : Nat}

/-- Find one physical page. Vacant positions and positions outside capacity read as zero. -/
def readPage : {height : Nat} → Tree pageLog height → Nat → Sector pageLog
  | _, .zero, _ => PackedNat.zero
  | _, .leaf data, i => if i = 0 then data else PackedNat.zero
  | h + 1, .branch l r, i =>
    if i < 2 ^ h then l.readPage i else r.readPage (i - 2 ^ h)

/-- Dense byte specification, including every physical zero and every padding byte. -/
def toList : {height : Nat} → Tree pageLog height → List UInt8
  | h, .zero => List.replicate (capacity pageLog h) 0
  | _, .leaf data => KBytes.unpack (2 ^ pageLog) data.val
  | _, .branch l r => l.toList ++ r.toList

/-- A physical range clipped to the subtree capacity. Returns a `KBytes` rope whose
leaves come from intersecting sectors or zero subtrees. Each visited branch sends
only the intersecting part of the request to each child. -/
def readRange : {height : Nat} → Tree pageLog height → Nat → Nat → KBytes
  | h, .zero, off, count => .leaf (min count (capacity pageLog h - off)) 0
  | _, .leaf data, off, count =>
    (KBytes.leaf (2 ^ pageLog) data.val).slice (min off (2 ^ pageLog))
      (min count (2 ^ pageLog - off))
  | h + 1, .branch l r, off, count =>
    let half := capacity pageLog h
    if count = 0 then KBytes.empty
    else if off + count ≤ half then l.readRange off count
    else if half ≤ off then r.readRange (off - half) count
    else l.readRange off (half - off) ++ r.readRange 0 (count - (half - off))

end Tree

/-- A file with an exact logical byte length and a capacity witness. -/
structure File (pageLog : Nat) where
  height : Nat
  byteLength : Nat
  root : Tree pageLog height
  fits : byteLength ≤ capacity pageLog height

namespace File

variable {pageLog : Nat}

/-- The logical bytes, in order. -/
def toList (f : File pageLog) : List UInt8 := f.root.toList.take f.byteLength

/-- Read up to `count` logical bytes. EOF and empty windows produce an empty result. -/
def readRange (f : File pageLog) (off count : Nat) : KBytes :=
  f.root.readRange off (min count (f.byteLength - off))

/-- Read exactly `count` bytes, using zeros at and beyond EOF. -/
def readPadded (f : File pageLog) (off count : Nat) : KBytes :=
  let bytes := f.readRange off count
  if bytes.len = count then bytes else bytes ++ .leaf (count - bytes.len) 0

/-- Read one byte, using zero at and beyond EOF. -/
def readByte (f : File pageLog) (off : Nat) : UInt8 :=
  ((f.readRange off 1).get? 0).getD 0

/-- Read tile `index` of width `2 ^ widthLog` bytes into a little-endian packed value.
The low byte is the first byte of the tile. Missing high bytes are zero. -/
def readAligned (f : File pageLog) (widthLog index : Nat) : PackedLog widthLog :=
  let bytes := f.readRange (index * 2 ^ widthLog) (2 ^ widthLog)
  PackedNat.ofNatWrap (bytes.read 0 bytes.len)

/-- Read page `index`, with zero padding at EOF. -/
def readPage (f : File pageLog) (index : Nat) : Sector pageLog :=
  f.readAligned pageLog index

end File

end Silmaril.Machine.HDD
