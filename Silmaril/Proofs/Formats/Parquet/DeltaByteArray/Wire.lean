module

public import Silmaril.Formats.Parquet.DeltaByteArray.Wire.Defs
import Silmaril.Formats.Parquet.DeltaByteArray.Thms
import Silmaril.Formats.Parquet.DeltaLengthByteArray.Thms
import Silmaril.Formats.Parquet.DeltaBinaryPacked.Complete.Thms
import Silmaril.Formats.Parquet.Hybrid.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaByteArray.Wire

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DeltaByteArray

variable {l : Limits} {n : Nat} {s : Bytes} {p k : DeltaBinaryPacked.Stream}
  {suffixes values : List Bytes}

public theorem first_zero {limit budget : Nat} {ps : List Int32}
    (h : Reconstruction limit budget .empty ps suffixes values) : ps.headD 0 = 0 := by
  cases h with
  | done => rfl
  | next joined _ =>
    have fits := joined.prefixFits
    have sign := joined.nonnegative
    rw [show Bytes.empty.length = 0 from rfl] at fits
    apply Int32.toInt_inj.mp
    simp only [List.headD_cons, Int32.toInt_zero]
    omega

public theorem streams_read (w : Streams l n s.toList p k suffixes) :
    let rest := k.wire ++ suffixes.flatMap Bytes.toList
    DeltaBinaryPacked.parsePrefix .int32 l.prefixes n s = .ok (p, rest) ∧
      DeltaBinaryPacked.parsePrefix .int32 l.suffixes.lengths n (.ofList rest) =
        .ok (k, suffixes.flatMap Bytes.toList) ∧
      decode l n s = reconstruct l (p.reconstruct .int32) suffixes := by
  intro rest
  have left : DeltaBinaryPacked.parsePrefix .int32 l.prefixes n s = .ok (p, rest) :=
    DeltaBinaryPacked.parsePrefix_iff.mpr ⟨by simpa using w.outer, w.bytes, w.prefixes⟩
  have right : DeltaBinaryPacked.parsePrefix .int32 l.suffixes.lengths n (.ofList rest) =
      .ok (k, suffixes.flatMap Bytes.toList) :=
    DeltaBinaryPacked.parsePrefix_iff.mpr ⟨by simpa [rest] using w.inner, Bytes.toList_ofList _, w.lengths⟩
  refine ⟨left, right, ?_⟩
  simp only [decode, left, DeltaLengthByteArray.decode, right, DeltaLengthByteArray.assemble_ok_iff.mpr w.assembled,
    Except.mapError, bind, Except.bind]

public theorem decode_iff :
    decode l n s = .ok values ↔ DeltaByteArray.Wire l n s.toList values := by
  constructor
  · intro h
    unfold decode at h
    cases first : DeltaBinaryPacked.parsePrefix .int32 l.prefixes n s with
    | error => simp [first, Except.mapError, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨p, rest⟩ := pair
      simp only [first, Except.mapError, bind, Except.bind] at h
      cases second : DeltaLengthByteArray.decode l.suffixes n (.ofList rest) with
      | error => simp [second] at h
      | ok suffixes =>
        simp only [second] at h
        obtain ⟨outer, bytes, prefixes⟩ := DeltaBinaryPacked.parsePrefix_iff.mp first
        obtain ⟨k, payload, inner, wire, _, lengths, assembled, _⟩ := DeltaLengthByteArray.decode_sound second
        rw [assembled.wire] at wire assembled
        rw [Bytes.toList_ofList] at wire
        rw [Bytes.length_ofList, wire] at inner
        exact ⟨p, k, suffixes, ⟨by rw [bytes, wire], by simpa using outer, inner, prefixes, lengths, assembled⟩,
          (reconstruct_ok_iff.mp h).2⟩
  · rintro ⟨p, k, suffixes, w, chain⟩
    rw [(streams_read w).2.2]
    exact reconstruct_ok_iff.mpr ⟨first_zero chain, chain⟩

private theorem extra_payload {limit : Nat} {lengths : List Int32} {xs : List Bytes}
    (sizes : lengths.map Int32.toInt = xs.map (fun v => (v.length : Int)))
    (bounded : ∀ v ∈ xs, v.length ≤ limit) (extra : List UInt8) (ne : extra ≠ []) (acc : List Bytes) :
    DeltaLengthByteArray.Internal.readValues limit lengths (xs.flatMap Bytes.toList ++ extra) acc =
      .error .trailingBytes := by
  induction lengths generalizing xs acc with
  | nil =>
    cases xs with
    | nil => cases extra <;> first | contradiction | rfl
    | cons => simp at sizes
  | cons a lengths ih =>
    cases xs with
    | nil => simp at sizes
    | cons x xs =>
      obtain ⟨size, sizes⟩ := List.cons.inj sizes
      rw [List.forall_mem_cons] at bounded
      let rest := xs.flatMap Bytes.toList ++ extra
      have take : Hybrid.takeExact x.length (x.toList ++ rest) = .ok (x.toList, rest) :=
        Hybrid.takeExact_ok_iff.mpr ⟨Bytes.length_toList x, rfl⟩
      have one : DeltaLengthByteArray.Internal.readOne limit a (x.toList ++ rest) = .ok (x, rest) := by
        simp [DeltaLengthByteArray.Internal.readOne, size, Nat.not_lt.mpr bounded.1, take]
      rw [List.flatMap_cons, List.append_assoc, DeltaLengthByteArray.Internal.readValues, one]
      exact ih sizes bounded.2 (x :: acc)

/-- The three byte caps must admit the extra bytes to reach the trailing-data
check. No previous-value reconstruction runs on that error. -/
public theorem trailing (w : Streams l n s.toList p k suffixes) (extra : List UInt8) (ne : extra ≠ [])
    (outer : s.length + extra.length ≤ l.prefixes.bytes)
    (inner : (k.wire ++ suffixes.flatMap Bytes.toList).length + extra.length ≤ l.suffixes.lengths.bytes)
    (payload : (suffixes.flatMap Bytes.toList).length + extra.length ≤ l.suffixes.payloadBytes) :
    decode l n (.ofList (s.toList ++ extra)) = .error (.suffixStream .trailingBytes) := by
  let data := suffixes.flatMap Bytes.toList ++ extra
  have left : DeltaBinaryPacked.parsePrefix .int32 l.prefixes n (.ofList (s.toList ++ extra)) =
      .ok (p, k.wire ++ data) :=
    DeltaBinaryPacked.parsePrefix_iff.mpr ⟨by simpa using outer, by simp [w.bytes, data], w.prefixes⟩
  have right : DeltaBinaryPacked.parsePrefix .int32 l.suffixes.lengths n (.ofList (k.wire ++ data)) =
      .ok (k, data) :=
    DeltaBinaryPacked.parsePrefix_iff.mpr ⟨by simpa [data, Nat.add_assoc] using inner, Bytes.toList_ofList _, w.lengths⟩
  have size : data.length ≤ l.suffixes.payloadBytes := by simpa [data] using payload
  have bad : DeltaLengthByteArray.assemble l.suffixes (k.reconstruct .int32) data = .error .trailingBytes := by
    rw [DeltaLengthByteArray.assemble, ite_eq_right (Nat.not_lt.mpr size)]
    exact extra_payload w.assembled.sizes w.assembled.valueLimit extra ne []
  simp only [decode, left, DeltaLengthByteArray.decode, right, bad, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.DeltaByteArray.Wire
