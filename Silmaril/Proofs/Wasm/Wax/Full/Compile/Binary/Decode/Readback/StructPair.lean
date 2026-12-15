module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.TypeSectionThms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericThms
import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary.Decode
open Binary.Decode.NumericGroups Validate.StructPair

private theorem emit_member (i : Nat) (hi : i < 2 ^ 32) :
    Emits (Binary.subType (member i)) (memberBytes i) := by
  have e := emits_sN (bits := 33) (i := (i : Int)) "type index" (by omega) (by omega)
  have n := emits_u32 (n := 1) "vector length" (by decide)
  have h := emits_seq (emits_byte 0x5f)
    (emits_seq n (emits_seq (emits_seq (emits_byte 0x63) e) (emits_byte 0)))
  have h₁ : Binary.uleb 1 = [1] := by rw [Binary.uleb]; rfl
  simpa [member, memberBytes, Binary.subType, Binary.describedCompType, Binary.compType,
    Binary.vec, Binary.fieldType, Binary.storageType, Binary.valType, Binary.refType,
    Binary.heapType, Binary.mutFlag, h₁] using h

private theorem pair_fits (n : Nat) (hn : n + 1 < 2 ^ 32) :
    Fits.recType (group (n + 1) n) := by
  simp [group, member, Fits.recType, Fits.subType, Fits.compType, Fits.fieldType,
    Fits.storageType, Fits.valType, Fits.refType, Fits.heapType]
  omega

private theorem emit_two {s t : Target.BSubType} {a b : List UInt8}
    (hs : Emits (Binary.subType s) a) (ht : Emits (Binary.subType t) b) :
    Emits (Binary.recType #[(none, s), (none, t)]) ([0x4e, 2] ++ a ++ b) := by
  have h₂ : Binary.uleb 2 = [2] := by rw [Binary.uleb]; rfl
  have h := emits_seq (emits_byte 0x4e)
    (emits_seq (emits_u32 (n := 2) "vector length" (by decide)) (emits_seq hs ht))
  simpa [Binary.recType, Binary.vec, h₂] using h

private theorem emit_pair (n : Nat) (hn : n + 1 < 2 ^ 32) :
    Emits (Binary.recType (group (n + 1) n)) (pairBytes n) :=
  emit_two (emit_member _ hn) (emit_member n (by omega))

private theorem norm_pair (n : Nat) : Norm.recType (group (n + 1) n) = group (n + 1) n := by
  simp [group, member, Norm.recType, Norm.subType, Norm.compType]

private theorem signatures (ss : List Signature) (h : signaturesBound ss < 2 ^ 32) :
    bounded ss ∧ ss.length ≤ signaturesBound ss ∧
      (ss.flatMap sigBytes).length ≤ signaturesBound ss := by
  induction ss with
  | nil => simp [bounded, signaturesBound]
  | cons s ss ih =>
    have he : signaturesBound (s :: ss) =
        11 + s.params.length + s.results.length + signaturesBound ss := by simp [signaturesBound]
    have hp : s.params.length < 2 ^ 32 := by omega
    have hr : s.results.length < 2 ^ 32 := by omega
    obtain ⟨hb, hl, hw⟩ := ih (by omega)
    have hs := (Binary.Decode.NumericGroups.singleton s hp hr).2.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hp, hr⟩
      · exact hb x hx
    · simp only [List.length_cons]; omega
    · simp only [List.flatMap_cons, List.length_append]; omega

private theorem bounds (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    bounded pre ∧ bounded post ∧ pre.length + 1 + post.length < 2 ^ 32 ∧
      (typesPayload pre post).length ≤ payloadBound pre post := by
  unfold payloadBound at hs ⊢
  obtain ⟨hp, lp, ep⟩ := signatures pre (by omega)
  obtain ⟨hq, lq, eq⟩ := signatures post (by omega)
  refine ⟨hp, hq, by omega, ?_⟩
  have hc := uleb_length_le 5 (pre.length + 1 + post.length) (by decide) (by omega)
  have hi := sleb_length_le 5 (↑(pre.length + 1) : Int) (by decide) (by omega) (by omega)
  have hj := sleb_length_le 5 (pre.length : Int) (by decide) (by omega) (by omega)
  simp only [typesPayload, frameBytes, pairBytes, memberBytes, List.length_append,
    List.length_cons, List.length_nil]
  omega

public theorem module_counts (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    bounded pre ∧ bounded post ∧ pre.length + 1 + post.length < 2 ^ 32 := by
  obtain ⟨hp, hq, hn, _⟩ := bounds pre post hs
  exact ⟨hp, hq, hn⟩

public theorem module_sizes (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    (typesPayload pre post).length ≤ payloadBound pre post ∧
      (Binary.Decode.frame (1, typesPayload pre post)).length ≤ payloadBound pre post + 6 ∧
      (typesBytes pre post).size ≤ payloadBound pre post + 14 := by
  have h := (bounds pre post hs).2.2.2
  have hl := uleb_length_le 5 (typesPayload pre post).length (by decide) (by omega)
  simp only [typesBytes, ByteArray.size, List.size_toArray, Binary.Decode.frame, header,
    List.length_append, List.length_cons, List.length_nil]
  omega

private theorem decode_only {p : List UInt8} {ts : List Target.BRecType}
    (hs : p.length < 2 ^ 32)
    (ha : Acc.known {} (rawTypeSection 8 p) =
      .ok { lastRank := some 0, lastId := 1, m := { types := ts } }) :
    decodeModule ⟨(header ++ Binary.Decode.frame (1, p)).toArray⟩ =
      .ok { output := { payload := { types := ts } }, layout := [(1, none)] } := by
  have hh := splitModule_typeSection p [] hs
  simp only [List.append_nil, List.length_nil, splitSections, Except.map] at hh
  simp only [decodeModule, hh]
  simp [rawTypeSection] at ha
  simp [rawTypeSection, ha, decodeBodies, hintSectionNames, placementIssues, bind, Except.bind, pure, Except.pure]

private theorem write_only {p : List UInt8} {ts : List Target.BRecType}
    (hne : ts ≠ []) (he : Emits (Binary.sect 1 (Binary.vec Binary.recType ts)) (Binary.Decode.frame (1, p))) :
    Binary.moduleBytes { types := ts } = .ok ⟨(header ++ Binary.Decode.frame (1, p)).toArray⟩ := by
  have hn : Binary.nameSection {} true = pure () := by rfl
  have hw : Emits (Binary.output { payload := { types := ts } }) (header ++ Binary.Decode.frame (1, p)) := by
    simpa [Binary.output, hne, hn, header] using emits_seq (emits_bytes header) he
  unfold Binary.moduleBytes Binary.outputBytes Binary.run
  rw [hw]
  simp [Except.map]

public theorem module_readback (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Binary.moduleBytes (typesModule pre post) = .ok (typesBytes pre post) ∧
      decodeModule (typesBytes pre post) =
        .ok { output := { payload := typesModule pre post }, layout := [(1, none)] } ∧
      ∀ cd, Validate.checkModule (typesModule pre post) cd = .ok := by
  obtain ⟨hp, hq, hn, hb⟩ := bounds pre post hs
  have hi : pre.length + 1 < 2 ^ 32 := by omega
  have hl := Nat.lt_of_le_of_lt hb hs
  obtain ⟨ew, rd⟩ := Binary.Decode.NumericGroups.typeSection pre post hp hq hn
    (pair_fits _ hi) (emit_pair _ hi) hl
  rw [norm_pair] at rd
  refine ⟨write_only ?_ ew, decode_only hl (rd 8 {} rfl), ?_⟩
  · simp [types]
  · exact fun cd => (Validate.StructPair.mutual_ok pre post cd).2

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups
