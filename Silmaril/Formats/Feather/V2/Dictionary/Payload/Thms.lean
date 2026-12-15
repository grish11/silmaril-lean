module

public import Silmaril.Formats.Feather.V2.Dictionary.Payload.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload.Column
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Payload.Chain

/-! The [variable-size layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L423-L453)
permits nonempty masked spans. The reader checks monotone signed LE32
offsets even there. Neither a zero initial offset nor an exact final
data endpoint is required. The [file rule](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1556-L1569)
uses footer order. These laws isolate the dictionary stages for a supplied
field. Native readIndexed also validates the schemas, global layout and
EOS, and checks all record headers before decoding the base. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Payload

open Arrow (Buffer FieldNode FileBlock Value)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.Stream (DictionaryValues utf8?)
open Arrow.Dictionary.Stream.Internal (readColumn valueField)
open Arrow.Dictionary.File.Delta (Update)
open Arrow.Dictionary.File.Delta.Internal (Budget checkUpdate checkDeltas decode loadDeltas)
open Updates (Entry FrameAt FooterVector Replay entry initial step)

variable {bitmap offsets data : KBytes} {lim : Arrow.Dictionary.File.Limits} {input : KBytes}
  {start : Nat} {m : BatchMessage} {f : Field} {delta : Bool} {i size : Nat} {b next : Budget}
  {d : FileBlock} {ds : List FileBlock} {xs : DictionaryValues} {es : List Entry} {vs : List DictionaryValues}

/-- Live UTF-8 is characterized by exact encoded bytes. Null slots still require both offsets. -/
theorem slot_iff (wf : bitmap.wf = true) (x : Option String) :
    Arrow.Body.CellWire (.utf8 bitmap offsets data) i (x.map Value.utf8) ↔ Slot bitmap offsets data i x :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.slot_iff wf x

/-- Independent bitmap, offsets, payload and null count for a typed column. -/
theorem column_iff (wf : bitmap.wf = true) (node : FieldNode) :
    Arrow.Body.readColumn node (.utf8 bitmap offsets data) = .ok (tagged xs) ↔
      ColumnAt node bitmap offsets data xs :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.column_iff wf node

/-- Full descriptor storage at its absolute file position, including masked bytes. -/
theorem window {ipc : Arrow.Limits} (wf : input.wf = true) (w : Layout ipc input start m)
    {b : Buffer} (h : b ∈ m.metadata.buffers) :
    (w.window b).wf = true ∧ (w.window b).len = b.length ∧
      (w.window b).toList = (input.toList.drop (start + b.offset)).take b.length :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.window wf w h

/-- Each slot retains its original range. Only a live slot constrains the text. -/
theorem span {ipc : Arrow.Limits} (wf : input.wf = true) (w : Layout ipc input start m)
    (h : w.Values xs) (j : Fin xs.length) :
    let bytes := w.window w.data
    ∃ lo hi, Offset (w.window w.offsets) j.val lo ∧ Offset (w.window w.offsets) (j.val + 1) hi ∧
      lo ≤ hi ∧ hi ≤ w.data.length ∧
      (bytes.slice lo (hi - lo)).toList = (input.toList.drop (start + w.data.offset + lo)).take (hi - lo) ∧
      ∀ s, xs[j.val] = some s → (bytes.slice lo (hi - lo)).toByteArray = s.toByteArray :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.span wf w h j

/-- After body and layout checks the native column result preserves every cell or error. -/
theorem read_eq (w : Layout lim.ipc input start m) :
    readColumn lim input start m valueField =
      (Arrow.Body.readColumn w.node w.column).mapError Arrow.Dictionary.Stream.Error.column :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.read_eq w

/-- Both directions use the original body geometry. The result retains the Utf8 tag. -/
theorem read_iff (wf : input.wf = true) (w : Layout lim.ipc input start m) :
    readColumn lim input start m valueField = .ok (tagged xs) ↔ w.Values xs :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.read_iff wf w

/-- The decoder projects nullable values and locates any column failure at this update. -/
theorem decode_eq (u : Update lim input f delta) (i : Nat) :
    (decode i u).map Subtype.val =
      ((readColumn lim input (u.descriptor.offset + u.descriptor.metadataLength) u.block.message
        valueField).map (·.map utf8?)).mapError (fun e => .dictionary i u.descriptor.offset (.message e)) :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.decode_eq u i

/-- Body evidence suffices to decode a particular update. -/
theorem decoded (wf : input.wf = true) (u : Update lim input f delta) (i : Nat)
    (h : ValuesAt lim.ipc input (entry u) xs) :
    ∃ values, decode i u = .ok values ∧ values.val = xs :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.decoded wf u i h

/-- Construct and decode one native update directly from original header and body evidence. -/
theorem update (wf : input.wf = true) (frame : FrameAt lim.ipc input d.offset size m)
    (pass : step lim.ipc f delta i d size m b = .ok next) (h : ValuesAt lim.ipc input (d, m) xs) :
    ∃ u, checkUpdate lim input f delta i d b = .ok (u, next) ∧ entry u.val = (d, m) ∧
      ∃ values, decode i u.val = .ok values ∧ values.val = xs :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.update wf frame pass h

/-- Native loading appends each witnessed delta to the given prefix in order. -/
theorem loaded (wf : input.wf = true) (us : List (Update lim input f true))
    (i : Nat) (base : Array (Option String)) (h : List.Forall₂ (ValuesAt lim.ipc input) (us.map entry) vs) :
    ∃ final, loadDeltas i base us = .ok final ∧ final.val.toList = base.toList ++ vs.flatten :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.loaded wf us i base h

/-- Independent preflight and payload witnesses suffice for a suffix at any ordinal. -/
theorem deltas (wf : input.wf = true) (base : Array (Option String))
    (r : Replay lim.ipc input f true i b ds (.ok (es, next)))
    (h : List.Forall₂ (ValuesAt lim.ipc input) es vs) :
    ∃ us, checkDeltas lim input f i b ds = .ok us ∧ us.val.map entry = es ∧
      ∃ final, loadDeltas i base us.val = .ok final ∧ final.val.toList = base.toList ++ vs.flatten :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.deltas wf base r h

/-- Every nullable value consumes one entry. Padded bytes and the sum
of successive dictionary sizes are separate charges in Updates.charges. -/
theorem entry_count {ipc : Arrow.Limits}
    (r : Replay ipc input f delta i b ds (.ok (es, next)))
    (h : List.Forall₂ (ValuesAt ipc input) es vs) :
    next.size = b.size + vs.flatten.length ∧ next.entries + vs.flatten.length = b.entries :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.entry_count r h

/-- Recover both native update checks, the base and the final dictionary
from the original footer order, independent preflight and all update bodies. -/
theorem chain {limits : Arrow.Dictionary.File.Delta.Limits} {e : Entry}
    (v : FooterVector limits.file.ipc input (d :: ds))
    (r : Replay limits.file.ipc input f false 0 (initial limits) (d :: ds) (.ok (e :: es, next)))
    (base : ValuesAt limits.file.ipc input e xs)
    (adds : List.Forall₂ (ValuesAt limits.file.ipc input) es vs) :
    ∃ u n us, checkUpdate limits.file input f false 0 d (initial limits) = .ok (u, n) ∧
      checkDeltas limits.file input f 1 n ds = .ok us ∧ entry u.val = e ∧ us.val.map entry = es ∧
      ∃ values, decode 0 u.val = .ok values ∧ values.val = xs ∧
        ∃ final, loadDeltas 1 values.val.toArray us.val = .ok final ∧
          final.val.toList = xs ++ vs.flatten :=
  Proofs.Formats.Feather.V2.Dictionary.Payload.chain v r base adds

end Silmaril.Formats.Feather.V2.Dictionary.Payload
