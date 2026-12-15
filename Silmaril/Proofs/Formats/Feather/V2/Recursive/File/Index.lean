module

public import Silmaril.Formats.Feather.V2.Recursive.File.Defs
public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import all Silmaril.Formats.Feather.V2.Recursive.File.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Feather.V2.Recursive.Position.Thms
import Silmaril.Formats.Feather.V2.Recursive.Schema.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.File

open Silmaril.Formats
open Arrow.RecursiveSchema
open Feather.V2.Recursive.File
open Feather.V2.Recursive.Position

variable {lim : Limits} {s input : KBytes} {schema : Schema} {blocks : List Arrow.FileBlock}

private theorem replay {d word count used : Nat} {fs : List Field}
    (w : FieldsWire s d word count fs used) :
    ∀ n, used ≤ n → readFieldsAt s (readFieldAtFor s d) count word n = .ok (fs, n - used) := by
  apply FieldsWire.rec
    (motive_1 := fun depth pos f k _ => ∀ n, k ≤ n →
      readFieldAtFor s depth pos n = .ok (f, n - k))
    (motive_2 := fun depth pos len xs k _ => ∀ n, k ≤ n →
      readFieldsAt s (readFieldAtFor s depth) len pos n = .ok (xs, n - k)) _ _ _ w
  · intro depth pos hdr kids k field arity _ ih n enough
    cases n with
    | zero => omega
    | succ n =>
      simp [readFieldAtFor, field, arity, ih n (by omega), Except.mapError,
        bind, Except.bind, pure, Except.pure, Nat.succ_sub_succ_eq_sub]
  · intro depth pos n _
    simp [readFieldsAt]
  · intro depth pos len target f xs a b off _ _ head tail n enough
    simp [readFieldsAt, off, head n (by omega), tail (n - a) (by omega),
      Except.mapError, bind, Except.bind, pure, Except.pure, Nat.sub_sub]

private theorem same {i d used : Nat} {fs : List Field}
    (w : Feather.V2.Recursive.Schema.FieldsAt s i fs d used) (n : Nat) (bound : d ≤ n) :
    Writer.equalFields (Writer.equalField n) fs fs = true := by
  induction w generalizing n with
  | nil => rfl
  | cons _ _ _ _ child tail =>
    cases n with
    | zero => omega
    | succ n =>
      simp [Writer.equalFields, Writer.equalField, Writer.equalFieldFor,
        child n (by omega), tail (n + 1) (by omega)]

public theorem compare_iff {i d used : Nat} (w : Feather.V2.Recursive.Schema.FieldsAt s i schema.fields d used)
    (n : Nat) (bound : d ≤ n) (other : Schema) :
    Writer.equalFields (Writer.equalField n) other.fields schema.fields = true ↔ other = schema := by
  exact ⟨Writer.equalSchemaFor_exact, fun eq => eq ▸ same w n bound⟩

open Arrow Temporal.Metadata in
private theorem vector_eq {ipc : Arrow.Limits} {d used : Nat} (w : FooterAt ipc s schema d used blocks) :
    fileFooterWith ipc s (roots s) = .ok ((w.fields.first, schema.fields.length), blocks) := by
  have h := w.header
  have root : fileFooterTable ipc s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have hdr : roots s (view w.payload) = .ok (w.fields.first, schema.fields.length) := by
    simp [roots, shape w.fields.shape, number w.fields.endian w.layout.objectBounds.2,
      empty w.fields.custom, empty w.fields.features, elements w.fields.vector, bind, Except.bind]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [fileFooterWith, root, empty w.dictionaries, empty h.custom, link w.schemaRef, require,
    layout h.source w.layout, hdr, fileRecordBlocks, elements w.vector,
    Nat.not_lt.mpr w.budget, entries, bind, Except.bind, pure, Except.pure]

public theorem footer_eq {d used : Nat} (w : FooterAt lim.ipc s schema d used blocks)
    (depth : d ≤ lim.depth) (count : used ≤ lim.ipc.fields) (arity : Feather.V2.Recursive.Schema.Arity schema.fields) :
    readFooter lim s = .ok ⟨schema, blocks⟩ := by
  have wire := (Feather.V2.Recursive.Schema.fields_iff w.header.source w.fields.fields _ _ _).mpr
    ⟨rfl, rfl, depth, arity⟩
  have fields := replay wire lim.ipc.fields count
  simp [readFooter, vector_eq w, readFieldAt, fields, Except.mapError,
    bind, Except.bind, pure, Except.pure]

public theorem index_eq (ix : IndexAt lim input schema blocks) :
    readIndex lim input = .ok ⟨schema, blocks⟩ := by
  obtain ⟨span, env, leading, marker⟩ := framing ix
  have matchFields := same ix.footer.fields.fields lim.depth ix.depthBound
  have foot := footer_eq (lim := lim) ix.footer ix.depthBound ix.fieldBound ix.arity
  simp [readIndex, span, foot, env, ix.fits, marker, leading, matchFields,
    Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Recursive.File
