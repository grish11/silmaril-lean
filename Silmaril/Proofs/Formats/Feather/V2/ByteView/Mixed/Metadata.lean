module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView.Mixed
open Temporal.Metadata

variable {ipc : Limits} {s : KBytes} {fs : List MixedFlat.Field}
  {length rows buffers entries perView total : Nat}

private theorem vectors (w : VectorsAt ipc s fs length rows buffers entries) :
    batchVectors ipc s (view w.msg.payload) = .ok ⟨rows, w.nodes, fs.length, w.regions, buffers⟩ := by
  simp [batchVectors, shape w.shape, number w.count w.msg.layout.objectBounds.2, w.signed,
    Nat.not_lt.mpr w.budget, elements w.nodeVector, elements w.bufferVector, check,
    bind, Except.bind, pure, Except.pure]

private def entry (s : KBytes) (first cap i : Nat) : Except MixedFlat.MetadataError Nat := do
  let n ← (uint s (first + 8 * i) 8).mapError .metadata
  if n ≥ 2^63 then throw (.negativeCount i)
  if n > cap then throw (.dataBufferLimit i)
  return n

private theorem counts {first : Nat} {cs : List Nat} (w : CountsAt s first perView cs) :
    (List.range cs.length).mapM (entry s first perView) = .ok cs := by
  unfold CountsAt at w
  generalize List.range cs.length = is at w ⊢
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [List.mapM_cons, ih]
    simp [entry, word h.1.1, Nat.not_le.mpr h.1.2, Nat.not_lt.mpr h.2,
      Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem preflight (w : VectorsAt ipc s fs length rows buffers entries) :
    MixedFlat.readMetadata ipc perView total fs s = (do
      if entries ≠ fs.countP (·.kind.isView) then throw (.countCardinality (fs.countP (·.kind.isView)) entries)
      let cs ← (List.range entries).mapM (entry s w.first perView)
      if cs.sum > total then throw .totalDataBufferLimit
      let expected := (fs.map (·.kind.baseBuffers)).sum + cs.sum
      if buffers ≠ expected then throw (.descriptorCount expected buffers)
      let ns ← ((List.range fs.length).mapM (readNodeAt s w.nodes)).mapError .metadata
      let bs ← ((List.range buffers).mapM (readBufferAt s w.regions)).mapError .metadata
      return ⟨⟨rows, ns, bs⟩, length, cs⟩) := by
  simp [MixedFlat.readMetadata, message_at w.msg (by decide), vectors w, Nat.not_lt.mpr w.fields,
    absent w.compression, elements w.variadic, Except.mapError, bind, Except.bind]
  rfl

public theorem cardinality_error (w : VectorsAt ipc s fs length rows buffers entries)
    (bad : entries ≠ fs.countP (·.kind.isView)) :
    MixedFlat.readMetadata ipc perView total fs s = .error (.countCardinality (fs.countP (·.kind.isView)) entries) := by
  rw [preflight w, ite_eq_left bad]
  rfl

public theorem total_error {cs : List Nat} (w : VectorsAt ipc s fs length rows buffers cs.length)
    (arity : cs.length = fs.countP (·.kind.isView)) (words : CountsAt s w.first perView cs)
    (bad : total < cs.sum) :
    MixedFlat.readMetadata ipc perView total fs s = .error .totalDataBufferLimit := by
  rw [preflight w, ite_eq_right (not_not.mpr arity), counts words]
  simp [bad, bind, Except.bind]
  rfl

public theorem descriptor_error {cs : List Nat} (w : VectorsAt ipc s fs length rows buffers cs.length)
    (arity : cs.length = fs.countP (·.kind.isView)) (words : CountsAt s w.first perView cs)
    (fit : cs.sum ≤ total) (bad : buffers ≠ (fs.map (·.kind.baseBuffers)).sum + cs.sum) :
    MixedFlat.readMetadata ipc perView total fs s =
      .error (.descriptorCount ((fs.map (·.kind.baseBuffers)).sum + cs.sum) buffers) := by
  rw [preflight w, ite_eq_right (not_not.mpr arity), counts words]
  simp [Nat.not_lt.mpr fit, bad, bind, Except.bind]
  rfl

public theorem metadata_eq {limits : MixedFlat.Limits} {m : MixedFlat.Metadata}
    (w : MetadataAt limits s fs m) :
    MixedFlat.readMetadata limits.observation.ipc limits.view.dataBuffers limits.totalDataBuffers fs s = .ok m := by
  have nodes := map_entries w.nodeWords (readNodeAt s w.nodes) (by
    intro i n h
    simp [readNodeAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have regions := map_entries w.descriptors (readBufferAt s w.regions) (by
    intro i b h
    simp [readBufferAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  rw [preflight w.toVectorsAt, ite_eq_right (not_not.mpr w.cardinality), counts w.words]
  simp only [Nat.not_lt.mpr w.total, ite_eq_right (not_not.mpr w.width), nodes, regions,
    ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem entry_error (w : VectorsAt ipc s fs length rows buffers entries)
    (arity : entries = fs.countP (·.kind.isView)) {front : List Nat} (i : Nat)
    (words : CountsAt s w.first perView front) (pos : front.length = i) (inside : i < entries)
    {n : Nat} (raw : s.readLE (w.first + 8 * i) 8 = some n) (bad : ¬ (n < 2^63 ∧ n ≤ perView)) :
    MixedFlat.readMetadata ipc perView total fs s =
      .error (if 2^63 ≤ n then .negativeCount i else .dataBufferLimit i) := by
  have head := counts words
  rw [pos] at head
  have here : entry s w.first perView i =
      .error (if 2^63 ≤ n then .negativeCount i else .dataBufferLimit i) := by
    by_cases high : 2^63 ≤ n
    · simp [entry, word raw, high, Except.mapError, bind, Except.bind]
      rfl
    · have over : perView < n := by omega
      simp [entry, word raw, high, over, Except.mapError, bind, Except.bind]
      rfl
  have split : List.range entries = List.range i ++ i :: (List.range entries).drop (i + 1) := by
    have e := List.take_append_drop (i + 1) (List.range entries)
    simpa [List.take_range, Nat.min_eq_left inside, List.range_succ, List.append_assoc] using e.symm
  rw [preflight w, ite_eq_right (not_not.mpr arity), split, List.mapM_append, head, List.mapM_cons, here]
  rfl

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed
