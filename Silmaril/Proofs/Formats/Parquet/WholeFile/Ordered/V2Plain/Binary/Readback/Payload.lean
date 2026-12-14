module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Metadata
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Arrow
open Arrow.RecursiveSchema.Batch.Semantics (Presence readPresence requiredNull)
open Arrow.RecursiveSchema.Batch.Writer (Part)
open Arrow.RecursiveSchema.Binary.Batch (binaryBuffers readBinary)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Column (windows)

public structure Region (body : KBytes) (buffer : Buffer) (piece : KBytes) : Prop where
  width : buffer.length = piece.len
  wf : (Body.sliceBuffer body buffer).wf = true
  bytes : (Body.sliceBuffer body buffer).toList = piece.toList

variable {body : KBytes} {v o b : Buffer}

@[expose] public def presence (bits : List (Option Unit)) : Presence :=
  ⟨Array.replicate bits.length true, (bits.map Option.isSome).toArray⟩

public theorem bitmap {bits : List (Option Unit)} (region : Region body v (Writer.emitBitmap bits))
    (i : Nat) (nullable : Bool) (allowed : nullable = false → ∀ x ∈ bits, x.isSome = true) :
    readPresence body i ⟨bits.length, bits.countP Option.isNone⟩ v nullable (Array.replicate bits.length true) =
      .ok (presence bits) := by
  have bit (j : Nat) (hj : j < bits.length) : Body.validAt (Body.sliceBuffer body v) j = some bits[j].isSome := by
    rw [Body.validAt_iff _ region.wf, region.bytes]
    exact (Body.validAt_iff _ (Writer.emitWords_wf _ _) _ _).mp (Writer.emitBitmap_valid _ _ hj)
  have count : (bits.map Option.isSome).countP (!·) = bits.countP Option.isNone := by
    rw [List.countP_map]
    congr 1
    funext x
    cases x <;> rfl
  have required : requiredNull nullable (presence bits) = none := by
    cases nullable
    · simp only [requiredNull, Bool.false_eq_true, ↓reduceIte, List.find?_eq_none]
      intro j hj
      have lt : j < bits.length := by simpa [presence] using hj
      simp [presence, lt, allowed rfl _ (List.getElem_mem lt)]
    · rfl
  unfold readPresence
  simp only [Array.size_replicate, ne_eq, not_true_eq_false, ↓reduceIte]
  have collect (f : Nat → Except Arrow.RecursiveSchema.Batch.Semantics.Error Bool)
      (k : List Bool → Except Arrow.RecursiveSchema.Batch.Semantics.Error Presence)
      (all : ∀ j (h : j < bits.length), f j = .ok bits[j].isSome)
      (done : k (bits.map Option.isSome) = .ok (presence bits)) :
      ((List.range bits.length).mapM f >>= k) = .ok (presence bits) := by
    have read : (List.range bits.length).mapM f = .ok (bits.map Option.isSome) :=
      range_exact.mpr ⟨by simp, fun j h => by simpa using all j (by simpa using h)⟩
    rw [read]; exact done
  apply collect
  · intro j h; simp only [bit j h]
  · simp only [count, not_true_eq_false, ↓reduceIte]
    unfold presence at required
    rw [required]; rfl

public theorem words (xs : List Int32) (h : Region body b (Writer.emitWords 4 (xs.map (·.toUInt32.toNat)))) :
    Parquet.Plain.decodeInt32 xs.length ⟨(Body.sliceBuffer body b).toByteArray⟩ = .ok xs := by
  have eq : (⟨(Body.sliceBuffer body b).toByteArray⟩ : Bytes) = Parquet.Plain.encodeInt32 xs := by
    apply Bytes.ext
    simp [Parquet.Plain.encodeInt32, Parquet.Plain.encodeWords, Parquet.Plain.writeUInt32Word,
      KBytes.toByteArray, h.bytes, Writer.emitWords_bytes, List.flatMap_map]
    rfl
  rw [eq, Parquet.Plain.decodeInt32_encodeInt32]

private theorem offsets {ws : List (List UInt8)} (small : (ws.map List.length).sum < 2^31)
    (offsets : Region body o (Part.binaryOffsets (ws.map List.length) small).encode)
    (data : Region body b (Part.octets ws).encode) (j : Nat) (bound : j ≤ ws.length) :
    Binary.Offsets.readOffset .i32 (binaryBuffers body o b) j = .ok ((ws.take j).map List.length).sum ∧
      ((ws.take j).map List.length).sum ≤ (Body.sliceBuffer body b).len := by
  obtain ⟨word, signed⟩ := Arrow.RecursiveSchema.Batch.Writer.binary_offset_at small (index := j) (by simpa using bound)
  rw [← List.map_take] at word signed
  have wf : (Part.binaryOffsets (ws.map List.length) small).encode.wf = true := Writer.emitWords_wf _ _
  rw [KBytes.readLE_eq _ wf, ← offsets.bytes, ← KBytes.readLE_eq _ offsets.wf] at word
  have size : (Body.sliceBuffer body b).len = (ws.map List.length).sum := by
    rw [← KBytes.length_toList _ data.wf, data.bytes, Arrow.RecursiveSchema.Batch.Writer.binary_octets]
    simp
  have le : ((ws.take j).map List.length).sum ≤ (Body.sliceBuffer body b).len := by
    rw [size, List.map_take]
    have eq := congrArg List.sum (List.take_append_drop j (ws.map List.length))
    rw [List.sum_append] at eq
    omega
  refine ⟨?_, le⟩
  simp only [Binary.Offsets.readOffset, Binary.Offsets.Width.bytes, Binary.Offsets.Width.signedLimit,
    binaryBuffers, word, Nat.not_le.mpr signed, Nat.not_lt.mpr le, ↓reduceIte]

private theorem window {ws : List (List UInt8)} (small : (ws.map List.length).sum < 2^31)
    (off : Region body o (Part.binaryOffsets (ws.map List.length) small).encode)
    (data : Region body b (Part.octets ws).encode) (j : Nat) (bound : j < ws.length) :
    ∃ lo hi, Binary.Offsets.readWindow .i32 (binaryBuffers body o b) j = .ok (lo, hi) ∧
      ((Body.sliceBuffer body b).slice lo (hi - lo)).toList = ws[j] := by
  obtain ⟨first, _⟩ := offsets small off data j bound.le
  obtain ⟨last, limit⟩ := offsets small off data (j + 1) bound
  simp only [List.take_succ_eq_append_getElem bound, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton] at last limit
  let lo := ((ws.take j).map List.length).sum
  let hi := lo + ws[j].length
  refine ⟨lo, hi, ?_, ?_⟩
  · simp [Binary.Offsets.readWindow, first, last, bind, Except.bind, lo, hi]
  · rw [KBytes.toList_slice _ _ _ data.wf (by dsimp [lo, hi]; omega), data.bytes]
    exact (Arrow.RecursiveSchema.Batch.Writer.binary_window small bound).2.2.2

private theorem collect {α β ε : Type} (xs : List β) (observe : α → β) (read : Nat → Except ε α)
    (each : ∀ j (h : j < xs.length), ∃ v, read j = .ok v ∧ observe v = xs[j]) :
    ∃ vs, (List.range xs.length).mapM read = .ok vs ∧ vs.map observe = xs := by
  choose val ok eq using each
  let vs := List.ofFn fun j : Fin xs.length => val j.val j.isLt
  refine ⟨vs, range_exact.mpr ⟨by simp [vs], ?_⟩, ?_⟩
  · intro i hi; simpa [vs] using ok i (by simpa [vs] using hi)
  · apply List.ext_getElem (by simp [vs])
    intro i _ hi; simpa [vs] using eq i hi

public theorem octets (xs : List (Option Bytes)) (nulls : Nat)
    (small : ((windows xs).map List.length).sum < 2^31)
    (off : Region body o (Part.binaryOffsets ((windows xs).map List.length) small).encode)
    (data : Region body b (Part.octets (windows xs)).encode) :
    ∃ vs, readBinary body ⟨xs.length, nulls⟩ o b (presence (xs.map (Option.map fun _ => ()))) = .ok vs ∧
      vs.map (Option.map KBytes.toList) = xs.map (Option.map Bytes.toList) := by
  let bits := xs.map (Option.map fun _ => ())
  let read := Arrow.RecursiveSchema.Binary.Batch.readSlot (binaryBuffers body o b) (presence bits)
  have each (j : Nat) (h : j < xs.length) :
      ∃ v, read j = .ok v ∧ v.map KBytes.toList = xs[j].map Bytes.toList := by
    obtain ⟨lo, hi, span, payload⟩ := window small off data j (by simpa [windows] using h)
    simp only [read, Arrow.RecursiveSchema.Binary.Batch.readSlot, span, bind, Except.bind]
    cases value : xs[j]
    · simp [presence, bits, h, value, pure, Except.pure]
    · simp [presence, bits, h, value, pure, Except.pure, binaryBuffers]
      simpa [windows, value] using payload
  obtain ⟨vs, walk, eq⟩ := collect (xs.map (Option.map Bytes.toList)) (Option.map KBytes.toList) read
    (by intro j hj; simpa using each j (by simpa using hj))
  have first := (offsets small off data 0 (by omega)).1
  refine ⟨vs, ?_, eq⟩
  unfold readBinary
  split
  · rename_i empty
    have : vs = [] := by simpa [List.length_eq_zero_iff.mp empty.1] using eq
    simp [this, pure, Except.pure]
  · simpa only [Binary.readOffset, first, List.length_map, bind, Except.bind] using walk

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
