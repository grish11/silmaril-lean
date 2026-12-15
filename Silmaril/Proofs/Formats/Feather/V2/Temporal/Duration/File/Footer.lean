module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.File.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.File.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Inversion

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.Duration (readField)
open Silmaril.Formats.Feather.V2.Temporal.Duration.File

variable {ipc : Limits} {s : KBytes} {ix : Index}

open Metadata in
private theorem complete (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix := by
  have h := w.header
  have root : fileFooterTable ipc s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have hdr : readField ipc s (view w.payload) = .ok ix.field := by
    have f := Duration.field h.source w.schema.field
    simp only [forward w.schema.field.link, bind, Except.bind] at f
    simp [readField, schemaFields, shape w.schema.shape, number w.schema.endian w.layout.objectBounds.2,
      elements w.schema.vector, Nat.not_lt.mpr w.schema.budget, empty w.schema.custom,
      empty w.schema.features, forward w.schema.field.link, f, bind, Except.bind, pure, Except.pure]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [readFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom, link w.schemaRef,
    require, layout h.source w.layout, hdr, fileRecordBlocks, elements w.vector,
    Nat.not_lt.mpr w.budget, entries, bind, Except.bind, pure, Except.pure]

open Inversion in
private theorem sound (read : readFooter ipc s = .ok ix) : Nonempty (FooterAt ipc s ix) := by
  obtain ⟨⟨f, blocks⟩, parsed, h⟩ := bind_ok read
  cases Except.ok.inj h
  obtain ⟨root, tableRead, h⟩ := bind_ok parsed
  obtain ⟨⟨⟩, dict, h⟩ := bind_ok h
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  obtain ⟨_, ref, h⟩ := bind_ok h
  obtain ⟨_, addr, h⟩ := bind_ok h
  obtain ⟨payload, payloadRead, h⟩ := bind_ok h
  obtain ⟨_, schemaRead, h⟩ := bind_ok h
  obtain ⟨_, blockRead, h⟩ := bind_ok h
  cases Except.ok.inj h
  have head := footer_root tableRead (empty custom)
  obtain ⟨rfl, child⟩ := table_at payloadRead
  rw [required addr] at ref
  obtain ⟨schema⟩ := Duration.schema_at head.source schemaRead
  obtain ⟨⟨first, count⟩, vec, h⟩ := bind_ok blockRead
  dsimp only at h
  split at h <;> try contradiction
  rename_i cap
  have entries := mapped h
  have size : count = blocks.length := by simpa using entries.length_eq
  subst count
  exact ⟨⟨layout root, layout payload, first, head, link ref (table_inside child), child, schema,
    empty dict, elements vec, Nat.le_of_not_gt cap, List.Forall₂.imp (fun _ _ e => block_at e) entries⟩⟩

public theorem footer_iff : readFooter ipc s = .ok ix ↔ Nonempty (FooterAt ipc s ix) :=
  ⟨sound, fun ⟨w⟩ => complete w⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.File
