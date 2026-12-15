module

public import Silmaril.Formats.Blob.Relation.Defs
public import Silmaril.Formats.JsonWire.Defs
public import Silmaril.Formats.JsonLines.Defs
public import Silmaril.Formats.Cbor.Interpret.Defs
public import Silmaril.Formats.Cbor.Drisl.Defs
public import Silmaril.Prelude.Blob.Codec.Defs

/-! # Blob images of whole JSON, JSON Lines and CBOR documents -/

@[expose] public section

namespace Silmaril.Blob

open Formats

abbrev JSONAst := JsonWire.Ast JsonWire.Decimal
abbrev JSONLAst := List JSONAst
abbrev CBORAst := Cbor.Value

instance : Silmaril.Image JSONAst JSONAst := Silmaril.Image.ofFn id
instance : Silmaril.Canon JSONAst JSONAst := Silmaril.Canon.ofFn id
instance : Silmaril.Image JSONLAst JSONLAst := Silmaril.Image.ofFn id
instance : Silmaril.Canon JSONLAst JSONLAst := Silmaril.Canon.ofFn id
instance : Silmaril.Image CBORAst CBORAst := Silmaril.Image.ofFn id
instance : Silmaril.Canon CBORAst CBORAst := Silmaril.Canon.ofFn id

/-- The projection is only used in logic. No concrete byte provider is needed. -/
noncomputable def octets (b : Blob) := (Formats.Bytes.mk b.out).toList

def ofOctets (w : List UInt8) : Blob := ofBytes (Formats.Bytes.ofList w).data

/-- The ordered RFC reader is sound and complete for the byte grammar. -/
def rfcJSON : Format JSONAst := fun a b => JsonWire.parse? ⟨b.out⟩ = some a

/-- One RFC text per LF-free line, in order, with an optional last LF.
CR remains part of the JSON text, including in CRLF. -/
def rfcJSONL : Format JSONLAst := fun as b =>
  ∃ ls, JsonLines.Framed .optional ls (octets b) ∧ (∀ l ∈ ls, JsonLines.lf ∉ l) ∧
    ls.mapM (fun l => JsonWire.parse? (Formats.Bytes.ofList l)) = some as

/-- RFC 8949 well-formedness with representation-level value equality. -/
def cbor : Format CBORAst := fun a b => Cbor.HasValue (octets b) a

/-- Constrain the actual input, even when some other encoding of the AST is valid. -/
def profiled (p : Cbor.Drisl.Profile) : Format CBORAst :=
  fun a b => cbor a b ∧ octets b ∈ Cbor.Drisl.language p

abbrev drisl := profiled .drislExactCid
abbrev atProtoDRISL := profiled .atprotoCoreExactCid

instance : Image JSONAst := ⟨rfcJSON⟩
instance : Image CBORAst := ⟨cbor⟩

/-- Select a line file explicitly, leaving list/sequence byte interpretations alone. -/
abbrev JSONLines := Format.View rfcJSONL
abbrev DRISL := Format.View drisl
abbrev ATProtoDRISL := Format.View atProtoDRISL

/-- One spelling, selected with Codec.pack. This structural printer is not RFC 8785 JCS. -/
def printedJSON : Codec JSONAst := ⟨fun a => (JsonWire.encode a).data⟩

universe u v
variable {S : Type u} {V : Type v} [Image S]

abbrev IsRFCJSON [Silmaril.Image JSONAst V] (s : S) (v : V) := IsFormat rfcJSON s v
abbrev IsRFCJSONL [Silmaril.Image JSONLAst V] (s : S) (v : V) := IsFormat rfcJSONL s v
abbrev IsCBOR [Silmaril.Image CBORAst V] (s : S) (v : V) := IsFormat cbor s v
abbrev IsDRISL [Silmaril.Image CBORAst V] (s : S) (v : V) := IsFormat drisl s v
abbrev IsATProtoDRISL [Silmaril.Image CBORAst V] (s : S) (v : V) := IsFormat atProtoDRISL s v

end Silmaril.Blob
