module

public import Silmaril.Formats.Cbor.Events.Defs

/-! # Interpreting a complete RFC 8949 item as an ordered CBOR value -/

@[expose] public section

namespace Silmaril.Formats.Cbor

namespace Interpret

/-- The item grammar supplies an even number of children for a map. -/
def pairs : List Value → List (Value × Value)
  | k :: v :: rest => (k, v) :: pairs rest
  | _ => []

/-- In a chunked string the grammar supplies chunks of one kind only. -/
def payload : Value → List UInt8
  | .bytes bs | .text bs => bs
  | _ => []

/-- Fold from the right. End events open an empty frame. Begin events collect its
children in wire order. Counts, matching brackets and chunk types are the event
reader's responsibility. This fold alone is not a syntax validator. -/
def step : Event → List (List Value) → List (List Value)
  | .uint n, vs :: s => (.uint n :: vs) :: s
  | .nint n, vs :: s => (.nint n :: vs) :: s
  | .simple n, vs :: s => (.simple n :: vs) :: s
  | .float w b, vs :: s => (.float w b :: vs) :: s
  | .bytes b, vs :: s => (.bytes b :: vs) :: s
  | .text b, vs :: s => (.text b :: vs) :: s
  | .tag n, (v :: vs) :: s => (.tag n v :: vs) :: s
  | .endArray _, s | .endMap _, s | .endIndefString, s => [] :: s
  | .beginArray _, xs :: vs :: s => (.array xs :: vs) :: s
  | .beginMap _, xs :: vs :: s => (.map (pairs xs) :: vs) :: s
  | .beginIndefBytes, xs :: vs :: s => (.bytes (xs.flatMap payload) :: vs) :: s
  | .beginIndefText, xs :: vs :: s => (.text (xs.flatMap payload) :: vs) :: s
  | _, _ => []

end Interpret

/-- One whole well-formed item, interpreted by the event reader. Argument width,
definiteness and chunk boundaries disappear. Order, duplicates and float bits survive. -/
def HasValue (w : List UInt8) (v : Value) : Prop :=
  w ∈ wellFormed ∧ (decodeEvents w).map (fun es => es.foldr Interpret.step [[]]) = some [[v]]

end Silmaril.Formats.Cbor
