module

public import Silmaril.Prelude.SQLite.Number.Defs
public import Silmaril.Prelude.Image.Partial.Defs
public import Silmaril.Prelude.Blob.Defs

/-! # SQL observations, optional payloads and NULL -/

@[expose] public section

namespace Silmaril.SQLite

universe u
variable {S : Type u}

abbrev ValueLike (S : Type u) [Image S] := Canon S
abbrev ValueLike? (S : Type u) [Image? S] := Canon? S

/-- The sole nullable SQL image is NULL. The carrier may have extra metadata. -/
abbrev IsNull [Image? S] (s : S) := CanonImage s (none : Value?)

class BareNull (S : Type u) [Image? S] where
  bareNull : S
  isNull : IsNull bareNull

class UniqueNulls (S : Type u) [Image? S] : Prop where
  unique : ∀ {s t : S}, IsNull s → IsNull t → s = t

instance : Image Value? := Silmaril.Image.ofPartial id
instance : PartialCanon Value Value? := PartialCanon.ofFn id
instance : NullableAgrees Value? := ⟨fun _ _ => eq_comm⟩
instance : NoImage Value (none : Value?) := ⟨fun _ h => by cases h⟩
instance : IsNull (none : Value?) := Silmaril.Canon.image _
instance : BareNull Value? := ⟨none, inferInstance⟩
instance : UniqueNulls Value? := ⟨fun h k => h.mem.symm.trans k.mem⟩

namespace Kind

/-- Select exactly one storage tag. No affinity or numeric conversion. -/
def select? : (k : Kind) → Value? → Option k.Payload
  | .text, some (.text x) => some x
  | .blob, some (.blob x) => some x
  | .real, some (.real x) => some x
  | .integer, some (.integer x) => some x
  | _, _ => none

/-- Optional typed evaluator for the selected SQL relation. Different
evaluators can succeed on different states of one carrier. -/
class Like? (k : Kind) (S : Type u) [SQLite.Image? S] where
  atomic : ∀ s : S, IsAtom Value? s
  get? : S → Option k.Payload
  spec : ∀ s x, get? s = some x ↔ Silmaril.IsImage s (some (k.tag x))

abbrev value? (k : Kind) [SQLite.Image? S] [k.Like? S] (s : S) := Like?.get? (k := k) s

/-- Stronger restriction under which a missing payload implies NULL for a
canonical nullable state. -/
class OrNull (k : Kind) (S : Type u) [SQLite.Image? S] : Prop where
  kind_eq : ∀ (s : S) {v : Value}, Silmaril.IsImage s (some v) → v.kind = k

end Kind

abbrev TextLike? (S : Type u) [Image? S] := Kind.text.Like? S
abbrev BlobLike? (S : Type u) [Image? S] := Kind.blob.Like? S
abbrev RealLike? (S : Type u) [Image? S] := Kind.real.Like? S
abbrev IntegerLike? (S : Type u) [Image? S] := Kind.integer.Like? S

abbrev TextLike (S : Type u) [Image S] [ValueLike S] := Kind.text.Canon S
abbrev BlobLike (S : Type u) [Image S] [ValueLike S] := Kind.blob.Canon S
abbrev RealLike (S : Type u) [Image S] [ValueLike S] := Kind.real.Canon S
abbrev IntegerLike (S : Type u) [Image S] [ValueLike S] := Kind.integer.Canon S

def Number.toValue : Number → Value
  | .integer i => .integer i
  | .real r => .real r

def Value.toNumber? : Value → Number?
  | .integer i => some (.integer i)
  | .real r => some (.real r)
  | _ => none

class NumberLike (S : Type u) [Image S] [ValueLike S] : Prop where
  numeric : ∀ s : S, (canon Value s).toNumber?.isSome

/-- Only numeric tags and NULL. Both integer and real projections are available. -/
class NumberLike? (S : Type u) [Image? S] [ValueLike? S] : Prop where
  numeric : ∀ (s : S) {v : Value}, IsImage s (some v) → v.toNumber?.isSome

def number [Image S] [ValueLike S] [NumberLike S] (s : S) : Number :=
  (canon Value s).toNumber?.get (NumberLike.numeric s)

def number? [Image? S] [ValueLike? S] (s : S) : Number? :=
  (canon Value? s).bind Value.toNumber?

instance : Image Number := Silmaril.Image.ofFn Number.toValue
instance : Canon Number := Silmaril.Canon.ofFn Number.toValue
instance : Image? Number := nullableImage Number
instance : Canon? Number := nullableCanon Number
instance : NullableAgrees Number := nullableAgrees Number
instance : NumberLike Number := ⟨fun n => by cases n <;> rfl⟩
instance : NumberLike Int64 := ⟨fun _ => rfl⟩
instance : NumberLike Real := ⟨fun _ => rfl⟩

instance : Image? Number? := Silmaril.Image.ofFn (Option.map Number.toValue)
instance : Canon? Number? := Silmaril.Canon.ofFn (Option.map Number.toValue)
instance : Image Number? := Silmaril.Image.ofPartial (Option.map Number.toValue)
instance : PartialCanon Value Number? := PartialCanon.ofFn (Option.map Number.toValue)
instance : NullableAgrees Number? := ⟨fun _ _ => eq_comm⟩
instance : NoImage Value (none : Number?) := ⟨fun _ h => by cases h⟩
instance : IsNull (none : Number?) := Silmaril.Canon.image _
instance : BareNull Number? := ⟨none, Silmaril.Canon.image _⟩
instance : NumberLike? Number? where
  numeric s _ h := by
    cases s with
    | none => cases h
    | some n => cases n <;> cases h <;> rfl

/-- Intrinsic BLOB projection. Only the SQL BLOB tag has a byte image. -/
def storedBlob? [Image? S] [ValueLike? S] (s : S) : Option Blob :=
  (Kind.blob.select? (canon Value? s)).map Blob.ofBytes

instance : Blob.Image Value := Silmaril.Image.ofPartial storedBlob?
instance : PartialCanon Blob Value := PartialCanon.ofFn storedBlob?
instance : Blob.Image Value? := Silmaril.Image.ofPartial storedBlob?
instance : PartialCanon Blob Value? := PartialCanon.ofFn storedBlob?

end Silmaril.SQLite
