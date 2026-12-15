module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4

variable {codec : BodyCompression.Lz4Frame.Limits} {body : KBytes}

-- Codec completeness gives equality of contents, not byte trees.
-- Identify the tree shape chosen by the native reader in each mode.
private theorem tree {p : Plan} {b : Expanded}
    (h : Internal.expandBuffer codec body p = .ok b) : b.bytes = piece body b := by
  obtain ⟨wire, mode⟩ := p
  cases mode with
  | empty | literal => cases Except.ok.inj h; rfl
  | compressed n =>
    unfold Internal.expandBuffer at h
    dsimp only at h
    cases eq : Silmaril.Formats.Compression.Lz4Frame.decode (frameBounds codec wire n)
        (BodyCompression.payload body wire).toList with
    | error => simp [eq, bind, Except.bind] at h
    | ok xs =>
      rw [eq] at h
      cases Except.ok.inj h
      simp only [piece, (BodyCompression.Internal.pack_sound xs).2]

private theorem trees {ps : List Plan} {out : List Expanded} {index : Nat}
    (h : Internal.expand codec body index ps = .ok out) :
    out.map (·.bytes) = out.map (piece body) := by
  induction ps generalizing index out with
  | nil => cases Except.ok.inj h; rfl
  | cons p ps ih =>
    rw [Internal.expand] at h
    cases first : Internal.expandBuffer codec body p with
    | error => simp [first, Except.mapError, bind, Except.bind] at h
    | ok b =>
      cases rest : Internal.expand codec body (index + 1) ps with
      | error => simp [first, rest, Except.mapError, bind, Except.bind] at h
      | ok tail =>
        rw [first, rest] at h
        cases Except.ok.inj h
        simp only [List.map_cons, tree first, ih rest]

private theorem pieces {xs ys : List Expanded}
    (plans : xs.map (·.plan) = ys.map (·.plan))
    (bytes : xs.map (·.bytes.toList) = ys.map (·.bytes.toList)) :
    xs.map (piece body) = ys.map (piece body) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨p, ps⟩ := List.cons.inj plans
      obtain ⟨v, vs⟩ := List.cons.inj bytes
      simp only [List.map_cons, ih ps vs, piece, p, v]

public theorem expand {declared : Nat} {wires : List Buffer} {bs : List Expanded}
    (wire : BodyWire codec declared body wires bs)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    ∃ out, BodyCompression.Lz4Frame.readBody codec declared body wires = .ok out ∧
      out.map (·.plan) = bs.map (·.plan) ∧ out.map (·.bytes.toList) = bs.map (·.bytes.toList) ∧
      out.map (·.bytes) = bs.map (piece body) ∧ (packed body bs).2.wf = true ∧
      Writer.PackedWire (packed body bs).2.toList 0 (out.map (·.bytes)) (packed body bs).1 := by
  obtain ⟨out, read, plans, bytes, wf⟩ := readBody_complete wire compact
  have exactPieces : out.map (·.bytes) = bs.map (piece body) := by
    unfold BodyCompression.Lz4Frame.readBody at read
    cases eq : Internal.prepare codec declared body wires with
    | error => simp [eq, bind, Except.bind] at read
    | ok ps =>
      rw [eq] at read
      exact (trees read).trans (pieces plans bytes)
  have all : ∀ b ∈ out.map (·.bytes), b.wf = true := by
    intro b mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact wf x hx
  refine ⟨out, read, plans, bytes, exactPieces, ?_⟩
  unfold packed
  rw [← exactPieces]
  exact ⟨Writer.packBuffers_wf _ _ all, Writer.packBuffers_exact _ all⟩

public theorem packed_length {declared : Nat} {wires : List Buffer} {bs : List Expanded}
    (wire : BodyWire codec declared body wires bs)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    (packed body bs).2.len = paddedSize bs := by
  obtain ⟨out, read, plans, _, parts, _, _⟩ := expand wire compact
  have checked := readBody_sound read
  unfold packed
  rw [← parts, Writer.packBuffers_length, List.map_map]
  let charge := fun (p : Plan) => p.expandedLength + Writer.padding p.expandedLength
  have sizes : out.map (fun b => b.bytes.len + Writer.padding b.bytes.len) =
      (out.map (·.plan)).map charge := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b mem
    simp only [Function.comp_apply, charge, (checked.exact b mem).1.2.2.1]
  rw [plans, List.map_map] at sizes
  exact congrArg List.sum sizes

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Lz4
