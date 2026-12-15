module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Presence
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows

open Silmaril.Formats
open Arrow.RecursiveSchema (Field Wire.Kind)
open Arrow.RecursiveSchema.Batch (FieldLayout Cursor)
open Arrow.RecursiveSchema.Batch.Semantics
open Arrow.Body (sliceBuffer offsetAt)
open Parquet.Plain (decodeFixedWidth_ok_iff)

variable {body : KBytes} {length : Nat}

public theorem list_at {b : Arrow.Buffer} {xs : Array Nat}
    (h : List.Forall₂ (fun i n => (sliceBuffer body b).readLE (4 * i) 4 = some n ∧ n < 2^31)
      (List.range (length + 1)) xs.toList) :
    PayloadWire body length .list (some b) (.list xs) :=
  .list (h.imp fun i n w => (Arrow.Body.offsetAt_iff _ i n).mpr w)

public theorem payload_eq (i : Nat) {k : Wire.Kind} {b : Option Arrow.Buffer} {p : Payload}
    (h : PayloadWire body length k b p) :
    readPayload body i length k b = .ok p := by
  cases h with
  | struct => rfl
  | @int32 b xs h =>
    have eq : Parquet.Plain.decodeInt32 length ⟨(sliceBuffer body b).toByteArray⟩ = .ok xs :=
      decodeFixedWidth_ok_iff.mpr ⟨by decide, h⟩
    simp [readPayload, readPayloadFor, eq, Except.map, Except.mapError]
  | @int64 b xs h =>
    have eq : Parquet.Plain.decodeInt64 length ⟨(sliceBuffer body b).toByteArray⟩ = .ok xs :=
      decodeFixedWidth_ok_iff.mpr ⟨by decide, h⟩
    simp [readPayload, readPayloadFor, eq, Except.map, Except.mapError]
  | @list b xs h =>
    have eq : ((List.range (length + 1)).mapM fun j =>
        match offsetAt (sliceBuffer body b) j with
        | some n => Except.ok n
        | none => Except.error (Error.offset i j)) = .ok xs.toList :=
      List.mapM_eq_ok_iff_forall₂.mpr (h.imp fun j v word => by simp [word])
    simp only [readPayload, readPayloadFor]
    erw [eq]
    simp [bind, Except.bind, pure, Except.pure]

public theorem columns_eq {r : Arrow.RecordBatch} {cap depth rows : Nat}
    {fs : List Field} {ls : List FieldLayout} {start stop : Cursor}
    (tree : Feather.V2.Recursive.Batch.Forest r body cap depth rows fs start ls stop)
    {vis : Array Bool} {cs : List Column} (h : ColumnsWire body vis fs ls cs) :
    decodeColumns (decodeColumn body depth vis) start.nodeIndex fs ls = .ok (cs, stop.nodeIndex) := by
  induction tree generalizing vis cs with
  | nil => cases h; rfl
  | @cons d rows name nullable k fields rest c n v b count first kids mid tail last
      _ _ _ _ _ _ _ own _ _ child sibling =>
    cases h with
    | cons head hs =>
      cases head with
      | @node _ _ _ _ _ _ _ _ _ pres payload cols bits values children =>
        have pos : first.nodeIndex = c.nodeIndex + 1 := by cases own <;> rfl
        have read := presence_eq c.nodeIndex bits
        have data := payload_eq c.nodeIndex (k := k) values
        change (standardDecoder Wire.Kind).readPayload body c.nodeIndex n k b pres = .ok payload at data
        have ck := child children
        have next := sibling hs
        rw [pos] at ck
        unfold decodeColumns decodeColumn at ck next ⊢
        simp only [decodeColumnsWith, decodeColumnWith]
        erw [read]
        simp only [Except.mapError, bind, Except.bind]
        rw [data]
        dsimp only
        erw [ck]
        simp only [pure, Except.pure]
        rw [next]

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows
