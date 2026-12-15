module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal.Metadata
open Silmaril.Formats.Feather.V1.FlatBuffers

variable {limits : Limits} {s : KBytes} {t : Table} {rec : RecordBatch} {len : Nat}

private theorem node {first i : Nat} {x : FieldNode} (h : readNodeAt s first i = .ok x) :
    LongAt s (first + 16 * i) x.length ∧ LongAt s (first + 16 * i + 8) x.nullCount := by
  obtain ⟨_, length, h⟩ := bind_ok h
  obtain ⟨_, nulls, h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨long length, long nulls⟩

private theorem buffer {first i : Nat} {x : Buffer} (h : readBufferAt s first i = .ok x) :
    LongAt s (first + 16 * i) x.offset ∧ LongAt s (first + 16 * i + 8) x.length := by
  obtain ⟨_, offset, h⟩ := bind_ok h
  obtain ⟨_, length, h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨long offset, long length⟩

private theorem record_payload (msg : MessageAt limits s 3 len) (eq : msg.payload = layout t)
    (h : batch limits s t = .ok rec) : Nonempty (BatchAt limits s rec len) := by
  obtain ⟨vectors, hdr, h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i counts
  obtain ⟨⟨⟩, plain, h⟩ := bind_ok h
  obtain ⟨⟨⟩, variadic, h⟩ := bind_ok h
  obtain ⟨ns, nodes, h⟩ := bind_ok h
  obtain ⟨bs, buffers, h⟩ := bind_ok h
  cases Except.ok.inj h
  obtain ⟨⟨⟩, slots, hdr⟩ := bind_ok hdr
  obtain ⟨rows, count, hdr⟩ := bind_ok hdr
  obtain ⟨⟨⟩, signed, hdr⟩ := bind_ok hdr
  split at hdr <;> try contradiction
  rename_i cap
  obtain ⟨⟨nf, nc⟩, nv, hdr⟩ := bind_ok hdr
  obtain ⟨⟨bf, bc⟩, bv, hdr⟩ := bind_ok hdr
  cases Except.ok.inj hdr
  have nsAt := mapped nodes
  have bsAt := mapped buffers
  have ncEq : nc = ns.length := by simpa using nsAt.length_eq
  have bcEq : bc = bs.length := by simpa using bsAt.length_eq
  subst nc
  subst bc
  have caps : ns.length ≤ limits.fields ∧ bs.length ≤ 3 * limits.fields := by simpa using counts
  refine ⟨⟨msg, eq.symm ▸ shape slots, eq.symm ▸ number count, of_decide_eq_true (checked signed),
    Nat.le_of_not_gt cap, nf, bf, eq.symm ▸ elements nv, eq.symm ▸ elements bv, caps.1, caps.2,
    eq.symm ▸ no_table plain, eq.symm ▸ empty variadic, ?_, ?_⟩⟩
  · exact List.Forall₂.imp (fun _ _ h => node h) nsAt
  · exact List.Forall₂.imp (fun _ _ h => buffer h) bsAt

public theorem record (read : readMessage limits s = .ok ⟨.recordBatch rec, len⟩) :
    Nonempty (BatchAt limits s rec len) := by
  obtain ⟨⟨tag, payload, length⟩, head, h⟩ := bind_ok read
  dsimp only at h
  split at h
  · cases eq : schema limits s payload <;>
      simp [eq, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at h
  · cases eq : batch limits s payload <;>
      simp [eq, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨msg, addr⟩ := message head
    exact record_payload msg addr eq
  · contradiction

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion
