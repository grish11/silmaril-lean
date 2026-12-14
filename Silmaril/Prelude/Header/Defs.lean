module

public import Silmaril.Prelude.Blob.Defs

/-! # Whole-header images

The parameters select the carrier's existing relations and evaluator. A file containing
a header may have trailing bytes. Use a separate read relation on that file.
-/

@[expose] public section

namespace Silmaril.Header

universe u v w

/-- Distinct raw headers have distinct whole-blob images. Totality and uniqueness
of the raw encoding are provided by the selected `Blob.Canon`. -/
class Faithful (R : Type u) [Blob.Image R] [Blob.Canon R] : Prop where
  injective : ∀ {r s : R}, Blob.toBlob r = Blob.toBlob s → r = s

/-- A carrier can denote zero, one or many raw headers. Its bytes are precisely
the relational composite, with no extra blob images and no omitted encodings. -/
class Images (R : Type u) (H : Type v) [Blob.Image R] [Blob.Canon R] [Faithful R]
    [Image R H] [Blob.Image H] : Prop where
  commutes : ∀ (h : H) (b : Blob),
    Blob.IsImage h b ↔ ∃ r : R, IsImage h r ∧ Blob.IsImage r b

/-- A specific header uses the supplied canonical raw projection. -/
class Specific (R : Type u) (H : Type v) [Blob.Image R] [Blob.Canon R] [Faithful R]
    [Image R H] [Blob.Image H] [Canon R H] : Prop extends Images R H

variable (R : Type u) [Blob.Image R] [Blob.Canon R] [Faithful R]
variable {H : Type v} [Image R H] [Blob.Image H] [Canon R H]

abbrev project [Specific R H] (h : H) : R := canon R h

/-- Lift any raw field, including fields whose type depends on the header. -/
abbrev field [Specific R H] {V : R → Sort w} (get : (r : R) → V r) (h : H) : V (project R h) :=
  get (project R h)

end Silmaril.Header
