module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Reader.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive

open Silmaril.Formats
open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Feather.V2.Recursive.File
open Feather.V2.Recursive.File.Traversal

variable {limits : Limits} {cap : Counts} {input : KBytes} {schema : Schema}
  {b : Arrow.FileBlock} {x : Selected}

private def Valid (fs : List Field) (x : Selected) : Prop :=
  x.observation.rows.length = x.observation.rowCount ∧
    ∀ row ∈ x.observation.rows, Arrow.RecursiveSchema.Batch.Rows.RowFits fs row

private theorem block_valid (h : readBlock limits schema input b = .ok x) : Valid schema.fields x := by
  unfold readBlock at h
  simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
  cases env : Arrow.readEnvelope limits.schema.ipc input b.offset with
  | error => simp [env] at h
  | ok v =>
    cases v with
    | eos => simp [env, throw] at h
    | metadata n =>
      simp only [env] at h
      split at h
      · contradiction
      · cases hdr : Arrow.RecursiveSchema.Wire.batchHeader limits.schema.ipc (input.slice (b.offset + 8) n) with
        | error => simp [hdr] at h
        | ok header =>
          simp only [hdr] at h
          split at h
          · contradiction
          · cases frame : Arrow.RecursiveSchema.Batch.readFrame limits schema input b.offset with
            | error => simp [frame] at h
            | ok f =>
              cases rows : Arrow.RecursiveSchema.Batch.Rows.decode f with
              | error => simp [frame, rows] at h
              | ok out =>
                simp only [frame, rows, Except.ok.injEq] at h
                subst x
                have wire := Arrow.RecursiveSchema.Batch.Rows.decode_wire rows
                exact ⟨wire.count.trans wire.rowCount.symm, wire.typed⟩

private theorem step_valid {u : Counts} (h : step limits cap schema input u b = .ok x) :
    Valid schema.fields x := by
  unfold step at h
  split at h
  · contradiction
  cases src : readBlock limits schema input b with
  | error => simp [src] at h
  | ok y =>
    simp [src, ite_eq_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact block_valid src

private theorem walk_valid {s : State} {bs : List Arrow.FileBlock} {out : Observed}
    (init : ∀ x ∈ s.reversed, Valid schema.fields x)
    (ok : walk limits cap schema input s bs = .ok out) :
    ∀ x ∈ out.batches, Valid out.schema.fields x := by
  induction bs generalizing s with
  | nil =>
    simp only [walk, Except.ok.injEq] at ok
    subst out
    simpa [State.result] using init
  | cons b bs ih =>
    cases next : step limits cap schema input s.used b with
    | error => simp [walk, next] at ok
    | ok x =>
      simp only [walk, next] at ok
      apply ih (s := s.push x) _ ok
      simpa [State.push] using And.intro (step_valid next) init

public theorem read_typed {out : Observed} (h : Traversal.read limits cap input = .ok out) :
    ∀ x ∈ out.batches, x.observation.rows.length = x.observation.rowCount ∧
      ∀ row ∈ x.observation.rows, Arrow.RecursiveSchema.Batch.Rows.RowFits out.schema.fields row := by
  cases ix : readIndex limits.schema input with
  | error => simp [Traversal.read, ix] at h
  | ok index =>
    simp only [Traversal.read, ix] at h
    exact walk_valid (by simp) h

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive
