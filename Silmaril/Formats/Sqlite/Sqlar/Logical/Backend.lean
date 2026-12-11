module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Defs

/-! Swappable algorithms for payload admission. Logical actions still consume
decoded entries. No backend is part of the observations or the specification. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

/-- Only a shorter BLOB can require inflation. -/
structure Packed where
  stored : ByteArray
  size : Nat
  shorter : stored.size < size

def packed? (r : Row) : Option Packed :=
  match r.data with
  | .blob b => if h : b.size < r.sz.toNat then some ⟨b, r.sz.toNat, h⟩ else none
  | _ => none

/-- The primitive contract uses the existing SQLAR byte relation, independent
of backend choice. For a shorter BLOB it depends on the library zlib semantics. -/
def Inflates (p : Packed) (raw : ByteArray) : Prop :=
  p.size = raw.size ∧ fileData raw p.stored

def Verdict (p : Packed) : Option ByteArray → Prop
  | some raw => Inflates p raw
  | none => ¬∃ raw, Inflates p raw

inductive Refusal where
  | unsupported | limit | failed
  deriving DecidableEq, Repr

/-- A completed negative verdict must certify invalidity. If a backend cannot
decide, it must return an outer refusal. -/
class Backend (β : Type) where
  inflate : β → Packed → Except Refusal (Option ByteArray)

namespace Backend
variable {β : Type} [Backend β]

def Sound (b : β) : Prop :=
  ∀ p a, inflate b p = .ok a → Verdict p a

/-- Total decisions for inputs within the profile's per-packed-BLOB cap. -/
def TotalOn (b : β) (l : Limits) : Prop :=
  ∀ p, Fits l .packedBytes p.stored.size → ∃ a, inflate b p = .ok a

structure Correct (b : β) (l : Limits) : Prop where
  sound : Sound b
  complete : TotalOn b l

/-- Local coverage for one archive. The backend can refuse other requests. -/
def Handles (b : β) (xs : List Row) : Prop :=
  ∀ r ∈ xs, ∀ p, packed? r = some p → ∃ a, inflate b p = .ok a

end Backend

inductive Reference where
  | leanZlib

def inflateRef (p : Packed) : Option ByteArray :=
  match Compression.zlibDecompress p.stored with
  | none => none
  | some raw => if p.size = raw.size then some raw else none

instance : Backend Reference where
  inflate _ p := .ok (inflateRef p)

/-- A backend-local input limit. It does not bound output allocation. -/
structure Capped (β : Type) where
  inner : β
  maxInput : Nat

variable {β : Type} [Backend β]

instance : Backend (Capped β) where
  inflate b p :=
    if p.stored.size ≤ b.maxInput then Backend.inflate b.inner p else .error .limit

end Silmaril.Formats.Sqlite.Sqlar.Logical
