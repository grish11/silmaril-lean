module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.Frame
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd

variable {limits : BodyCompression.Limits} {body : KBytes}

private theorem step {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

-- Expansion preserves contents. Identify the native tree as well so
-- the positional column witnesses can use the very same windows.
private theorem tree {p : BufferPlan} {b : ExpandedBuffer}
    (h : Internal.expandBuffer limits body p = .ok b) : b.bytes = piece body b := by
  obtain ⟨wire, mode⟩ := p
  cases mode with
  | empty | literal => cases Except.ok.inj h; rfl
  | zstd n =>
    obtain ⟨xs, _, h⟩ := step h
    split at h <;> try contradiction
    cases Except.ok.inj h
    simp only [piece, (Internal.pack_sound xs).2]

private theorem trees {ps : List BufferPlan} {out : List ExpandedBuffer} {i : Nat}
    (h : Internal.expandBuffers limits body i ps = .ok out) :
    out.map (·.bytes) = out.map (piece body) := by
  induction ps generalizing i out with
  | nil => cases Except.ok.inj h; rfl
  | cons p ps ih =>
    obtain ⟨b, first, h⟩ := step h
    obtain ⟨_, rest, h⟩ := step h
    cases Except.ok.inj h
    cases eq : Internal.expandBuffer limits body p <;> simp [eq, Except.mapError] at first
    subst b
    simp only [List.map_cons, tree eq, ih rest]

private theorem native {wires : List Buffer} {out : List ExpandedBuffer}
    (h : readBuffers limits body.len body wires = .ok out) :
    out.map (·.bytes) = out.map (piece body) := by
  unfold readBuffers at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := step h
  exact trees h

private theorem pieces {xs ys : List ExpandedBuffer}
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

public theorem expand {ds : List Buffer} {bs : List ExpandedBuffer}
    (w : BodyAt limits body ds bs) (compact : Internal.compactSource 32 body = true) :
    ∃ out, readBuffers limits body.len body ds = .ok out ∧
      out.map (·.plan) = bs.map (·.plan) ∧ out.map (·.bytes.toList) = bs.map (·.bytes.toList) ∧
      out.map (·.bytes) = bs.map (piece body) ∧ (packed body bs).2.wf = true ∧
      (packed body bs).2.len = paddedSize bs ∧
      Writer.PackedWire (packed body bs).2.toList 0 (out.map (·.bytes)) (packed body bs).1 := by
  obtain ⟨out, read, plans, bytes, wf⟩ := readBuffers_complete_of_charge (buffers w)
    w.physical w.count rfl w.aligned compact w.perBuffer w.compressed w.work
  have parts := (native read).trans (pieces plans bytes)
  have all : ∀ b ∈ out.map (·.bytes), b.wf = true := by
    intro b mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact wf x hx
  refine ⟨out, read, plans, bytes, parts, ?_⟩
  unfold packed
  rw [← parts]
  refine ⟨Writer.packBuffers_wf _ _ all, ?_, Writer.packBuffers_exact _ all⟩
  rw [Writer.packBuffers_length, List.map_map]
  let charge := fun (p : BufferPlan) => p.expandedLength + Writer.padding p.expandedLength
  have sizes : out.map (fun b => b.bytes.len + Writer.padding b.bytes.len) =
      (out.map (·.plan)).map charge := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b mem
    simp only [Function.comp_apply, charge, ((readBuffers_sound read).exact b mem).2.2.1]
  rw [plans, List.map_map] at sizes
  exact congrArg List.sum sizes

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd
