module

public import Silmaril.Formats.ThriftCompact.Wire.Indexed.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import all Silmaril.Formats.ThriftCompact.Wire.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

namespace Silmaril.Proofs.Formats.ThriftCompact.Wire.Indexed

open Silmaril.Formats ThriftCompact ThriftCompact.Wire Traversal

variable {reader : Reader} {depth offset : Nat} {bytes suffix : List UInt8} {spans : List Field}

/-- Indexing and skipping run the same field loop with different accumulators. -/
private def FoldOK (reader : Reader) (depth : Nat) (previous : Int) (offset : Nat)
    (bytes : List UInt8) (spans : List Field) : Prop :=
  ∀ {α : Type} {budget : Nat} {suffix : List UInt8},
    spans.length ≤ budget → reader.source.toList.drop offset = bytes ++ suffix →
    ∀ (read : Int → FieldType → α → Read α) (emit : α → Field → α),
    (∀ id type acc start stop, skipField reader depth type start = .ok ((), stop) →
      read id type acc start = .ok (emit acc ⟨id, type, start, stop⟩, stop)) → ∀ acc,
    foldFields reader read budget previous acc offset =
      .ok (spans.foldl emit acc, offset + bytes.length)

private theorem skip_of_fold (fold : FoldOK reader depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    skipField reader (depth + 1) (.payload .struct) offset = .ok ((), offset + bytes.length) := by
  have folded := fold count at_ (fun _ type _ => skipField reader depth type)
    (fun _ _ => ()) (by intro _ _ _ _ _ skipped; exact skipped) ()
  change skipValue reader (depth + 1) .struct offset = _
  rw [skipValue]
  exact folded

mutual
  private theorem fold_indexed {depth offset : Nat} {bytes : List UInt8} {spans : List Field} {previous : Int}
      (wire : IndexedFieldsWire reader.mode reader.limits depth previous offset bytes spans) :
      FoldOK reader depth previous offset bytes spans := by
    intro α budget suffix count at_ read emit step acc
    match wire with
    | .stop =>
      rw [foldFields]
      simp [compact, readFieldHeader_stop at_, Except.mapError, bind, Except.bind, pure, Except.pure]
    | .cons head tail =>
      rename_i id header payload type rest spans
      cases budget with
      | zero => simp at count
      | succ budget =>
        rw [List.append_assoc] at at_
        obtain ⟨hdr, skipped⟩ := indexed_step head at_
        have next : reader.source.toList.drop (offset + header.length + payload.length) = rest ++ suffix := by
          rw [Nat.add_assoc, ← List.length_append, ← List.drop_drop, at_, List.drop_left]
        have more := fold_indexed tail (by simpa using count : spans.length ≤ budget) next read emit step
        rw [foldFields]
        simp only [compact, hdr, Except.mapError, bind, Except.bind, step id type acc _ _ skipped]
        rw [more]
        simp [Nat.add_assoc]
  termination_by structural wire

  private theorem indexed_step {depth offset : Nat} {previous id : Int}
      {header payload suffix : List UInt8} {type : FieldType}
      (wire : IndexedFieldWire reader.mode reader.limits depth previous offset id header payload type)
      (at_ : reader.source.toList.drop offset = header ++ payload ++ suffix) :
      readFieldHeader reader.mode previous reader.source offset =
        .ok (.field id type, offset + header.length) ∧
      skipField reader depth type (offset + header.length) =
        .ok ((), offset + header.length + payload.length) := by
    have pos : reader.source.toList.drop offset = header ++ (payload ++ suffix) := by simpa using at_
    have body : reader.source.toList.drop (offset + header.length) = payload ++ suffix := by
      rw [← List.drop_drop, pos, List.drop_left]
    match wire with
    | .base field =>
      cases field with
      | value head data fits =>
        exact ⟨readFieldHeader_wire head pos, skipField_wire data fits body⟩
      | list head collection items count elements =>
        refine ⟨readFieldHeader_list head pos, ?_⟩
        simpa [Nat.add_assoc] using skipList_wire collection items count elements body
    | .struct head inner count =>
      exact ⟨readFieldHeader_wire (value := .struct []) head pos, skip_of_fold (fold_indexed inner) count body⟩
    | .structList head collection items count =>
      rename_i d listHeader data groups
      refine ⟨readFieldHeader_list head pos, ?_⟩
      rw [List.append_assoc] at body
      have hdr := readCollectionHeader_wire collection count body
      have next : reader.source.toList.drop (offset + header.length + listHeader.length) = data ++ suffix := by
        rw [← List.drop_drop, body, List.drop_left]
      change skipValue reader (d + 1) .list _ = _
      rw [skipValue]
      simpa only [compact, hdr, Except.mapError, bind, Except.bind, List.length_append, Nat.add_assoc]
        using skip_structs items next
  termination_by structural wire

  private theorem skip_structs {depth offset : Nat} {bytes suffix : List UInt8} {groups : List (List Field)}
      (wire : IndexedStructsWire reader.mode reader.limits depth offset bytes groups)
      (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
      skipMany (skipValue reader depth .struct) groups.length offset = .ok ((), offset + bytes.length) := by
    match wire with
    | .nil => simp [skipMany]
    | .cons head count tail =>
      rename_i d first spans rest groups
      rw [List.append_assoc] at at_
      have step := skip_of_fold (fold_indexed head) count at_
      change skipValue reader (d + 1) .struct offset = _ at step
      have next : reader.source.toList.drop (offset + first.length) = rest ++ suffix := by
        rw [← List.drop_drop, at_, List.drop_left]
      simp [skipMany, step, bind, Except.bind, skip_structs tail next, Nat.add_assoc]
  termination_by structural wire
end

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
    skipField reader (depth + 1) (.payload .struct) offset = .ok ((), offset + bytes.length) :=
  skip_of_fold (fold_indexed wire) count at_

end Silmaril.Proofs.Formats.ThriftCompact.Wire.Indexed
