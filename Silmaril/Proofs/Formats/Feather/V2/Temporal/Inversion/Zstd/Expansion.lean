module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Compressed
import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Thms
import Silmaril.Formats.Compression.Zstd.Format.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open BodyCompression (BufferPlan ExpandedBuffer)
open BodyCompression.Internal (wireCharge)
open Compressed (step unmap)

variable {limits : BodyCompression.Limits} {body : KBytes}

-- A successful iteration always yields. The empty suffix retains
-- the incoming charge, already within budget.
private theorem loop {plans : List BufferPlan} {i prior total : Nat}
    {f : BufferPlan × Nat → Nat → Except BodyCompression.Error (ForInStep Nat)}
    (h : forIn (plans.zipIdx i) prior f = .ok total) (fits : prior ≤ limits.compressedBytes)
    (one : ∀ p j n next, f (p, j) n = .ok next →
      wireCharge p + p.expandedLength ≤ limits.bufferBytes ∧
      n + wireCharge p ≤ limits.compressedBytes ∧ next = .yield (n + wireCharge p)) :
    (∀ p ∈ plans, wireCharge p + p.expandedLength ≤ limits.bufferBytes) ∧
      total = prior + (plans.map wireCharge).sum ∧ total ≤ limits.compressedBytes := by
  induction plans generalizing prior i with
  | nil =>
    cases Except.ok.inj h
    exact ⟨by simp, rfl, fits⟩
  | cons p ps ih =>
    rw [List.zipIdx_cons, List.forIn_cons] at h
    obtain ⟨next, first, rest⟩ := step h
    obtain ⟨small, paid, rfl⟩ := one _ _ _ _ first
    obtain ⟨others, eq, cap⟩ := ih rest paid
    exact ⟨by simpa using And.intro small others, by simpa [Nat.add_assoc] using eq, cap⟩

public theorem measured {plans : List BufferPlan} {n : Nat}
    (h : BodyCompression.Internal.measureBufferBytes limits plans = .ok n) :
    (∀ p ∈ plans, wireCharge p + p.expandedLength ≤ limits.bufferBytes) ∧
      n = (plans.map wireCharge).sum ∧ n ≤ limits.compressedBytes := by
  unfold BodyCompression.Internal.measureBufferBytes at h
  obtain ⟨_, scan, h⟩ := step h
  cases Except.ok.inj h
  have inv := loop scan (Nat.zero_le limits.compressedBytes)
  simp only [Nat.zero_add] at inv
  apply inv
  intro p j c next checked
  change (if limits.bufferBytes < wireCharge p + p.expandedLength then .error _
    else if limits.compressedBytes < c + wireCharge p then .error _
    else .ok (.yield (c + wireCharge p))) = Except.ok next at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  exact ⟨Nat.le_of_not_gt (by assumption), Nat.le_of_not_gt (by assumption), (Except.ok.inj checked).symm⟩

-- Replace the frame header parse in the IPC relation by the byte grammar.
-- The ordered stateful block chain and optional checksum are unchanged.
private theorem buffer {b : ExpandedBuffer} (w : BodyCompression.BufferWire limits body b) :
    MixedDay.Zstd.BufferAt limits body b := by
  obtain ⟨encoding, wf, size, meaning⟩ := w
  refine ⟨encoding, wf, size, ?_⟩
  cases mode : b.plan.encoding with
  | empty | literal => simpa only [mode] using meaning
  | zstd n =>
    rw [mode] at meaning
    obtain ⟨h, frame, window⟩ := meaning
    exact ⟨h, Silmaril.Formats.Compression.Zstd.Format.frameWire_admitted rfl frame, window⟩

public theorem expanded {len : Nat} {ds : List Buffer} {out : List ExpandedBuffer}
    (h : BodyCompression.readBuffers limits len body ds = .ok out) :
    len = body.len ∧ MixedDay.Zstd.BodyAt limits body ds out ∧
      BodyCompression.Internal.compactSource 32 body = true := by
  have wire := BodyCompression.readBuffers_sound h
  unfold BodyCompression.readBuffers at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i physical
  split at h <;> try contradiction
  rename_i count
  obtain ⟨_, extent, h⟩ := step h
  obtain ⟨_, compact, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  split at h <;> try contradiction
  obtain ⟨_, prep, _⟩ := step h
  have bound := unmap extent
  unfold BodyCompression.Internal.checkBodyExtent at bound
  split at bound <;> try contradiction
  split at bound <;> try contradiction
  rename_i aligned
  unfold BodyCompression.Internal.checkSource at compact
  split at compact <;> try contradiction
  rename_i small
  -- Identify the preflight plans with those of the actual expansion.
  obtain ⟨plans, planned, prep⟩ := step prep
  obtain ⟨_, _, prep⟩ := step prep
  obtain ⟨work, scan, prep⟩ := step prep
  obtain ⟨_, bytes, _⟩ := step prep
  rw [← wire.plans_of_planBuffers planned] at scan bytes
  obtain ⟨perBuffer, total, fits⟩ := measured bytes
  refine ⟨by omega, {
    source := wire.source, aligned := by omega, physical := Nat.le_of_not_gt physical,
    count := by rw [List.length_take] at count; omega,
    layout := wire.layout, descriptors := wire.descriptors, exact := fun b m => buffer (wire.exact b m),
    expanded := wire.expandedBound, perBuffer := ?_, compressed := ?_,
    work := (BodyCompression.frameWork_iff wire).mp ⟨work, scan⟩ }, small⟩
  · intro b mem
    rw [(wire.exact b mem).2.2.1]
    exact perBuffer b.plan (List.mem_map.mpr ⟨b, mem, rfl⟩)
  · rw [total, List.map_map] at fits
    exact fits

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd
