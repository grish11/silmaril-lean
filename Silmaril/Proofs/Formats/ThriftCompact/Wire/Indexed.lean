module

public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import all Silmaril.Formats.ThriftCompact.Wire.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

namespace Silmaril.Proofs.Formats.ThriftCompact.Wire.Indexed

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal

variable {reader : Reader} {depth offset : Nat} {bytes suffix : List UInt8} {spans : List Field}

private theorem field_step {previous id : Int} {header payload : List UInt8} {type : FieldType}
    (wire : FieldWire reader.mode reader.limits depth previous id header payload type)
    (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
    readFieldHeader reader.mode previous reader.source offset =
      .ok (.field id type, offset + header.length) ∧
    skipField reader depth type (offset + header.length) =
      .ok ((), offset + header.length + payload.length) := by
  rw [List.append_assoc] at at_
  have body : reader.source.toList.drop (offset + header.length) = payload ++ suffix := by
    rw [← List.drop_drop, at_, List.drop_left]
  cases wire with
  | value head data fits =>
    exact ⟨readFieldHeader_wire head at_, skipField_wire data fits body⟩
  | list head collection items count elements =>
    refine ⟨readFieldHeader_list head at_, ?_⟩
    simpa [Nat.add_assoc] using skipList_wire collection items count elements body

/-- Indexing and skipping use the same field loop with different accumulators. -/
private theorem fold_indexed {α : Type} {previous : Int} {budget : Nat}
    (wire : IndexedFieldsWire reader.mode reader.limits depth previous offset bytes spans)
    (count : spans.length ≤ budget) (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (read : Int → FieldType → α → Read α) (emit : α → Field → α)
    (step : ∀ id type acc start stop, skipField reader depth type start = .ok ((), stop) →
      read id type acc start = .ok (emit acc ⟨id, type, start, stop⟩, stop)) (acc : α) :
    foldFields reader read budget previous acc offset =
      .ok (spans.foldl emit acc, offset + bytes.length) := by
  induction wire generalizing budget acc with
  | stop =>
    rw [foldFields]
    simp [compact, readFieldHeader_stop at_, Except.mapError, bind, Except.bind, pure, Except.pure]
  | @field previous offset id header payload type rest spans head tail ih =>
    cases budget with
    | zero => simp at count
    | succ budget =>
      rw [List.append_assoc] at at_
      obtain ⟨hdr, skipped⟩ := field_step head at_
      have next : reader.source.toList.drop (offset + header.length + payload.length) = rest ++ suffix := by
        rw [Nat.add_assoc, ← List.length_append, ← List.drop_drop, at_, List.drop_left]
      have more := ih (by simpa using count : spans.length ≤ budget) next
      rw [foldFields]
      simp only [compact, hdr, Except.mapError, bind, Except.bind, step id type acc _ _ skipped]
      rw [more]
      simp [Nat.add_assoc]

public theorem readStruct_indexed (nesting : reader.limits.maxDepth = depth + 1)
    (wire : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    readStruct reader offset = .ok (spans, offset + bytes.length) := by
  have folded := fold_indexed wire count at_ (fun id type fields start => do
      let (_, stop) ← skipField reader depth type start
      pure (⟨id, type, start, stop⟩ :: fields, stop))
    (fun (fields : List Field) span => span :: fields)
    (by intro id type acc start stop skipped; simp [skipped, bind, Except.bind, pure, Except.pure]) []
  unfold readStruct
  rw [nesting]
  simp only [skipField, bind, Except.bind, pure, Except.pure] at folded ⊢
  rw [folded]
  simp

public theorem skipStruct_indexed
    (wire : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    skipField reader (depth + 1) (.payload .struct) offset = .ok ((), offset + bytes.length) := by
  have folded := fold_indexed wire count at_ (fun _ type _ => skipField reader depth type)
    (fun _ _ => ()) (by intro _ _ _ _ _ skipped; exact skipped) ()
  change skipValue reader (depth + 1) .struct offset = _
  rw [skipValue]
  exact folded

end Silmaril.Proofs.Formats.ThriftCompact.Wire.Indexed
