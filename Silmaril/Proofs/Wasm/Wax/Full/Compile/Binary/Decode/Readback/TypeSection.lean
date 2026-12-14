module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.TypeSectionDefs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericThms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary.Decode

-- Each successful step removes at least the id byte. Thus the suffix can use
-- its own byte length even when the module splitter had a larger budget.
private theorem split_eq (k j off : Nat) (bs : List UInt8)
    (hk : bs.length ≤ k) (hj : bs.length ≤ j) :
    splitSections k off bs = splitSections j off bs := by
  induction k generalizing j off bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, splitSections]
  | succ k ih =>
    cases bs with
    | nil => simp [splitSections]
    | cons id bs =>
      cases j with
      | zero => simp at hj
      | succ j =>
        simp only [splitSections]
        cases h : uleb? 5 bs with
        | none => rfl
        | some v =>
          obtain ⟨n, r⟩ := v
          have hl := uleb?_length h
          simp only [List.length_cons] at hk hj
          have ek : (r.drop n).length ≤ k := by simp only [List.length_drop]; omega
          have ej : (r.drop n).length ≤ j := by simp only [List.length_drop]; omega
          simp only [ih j _ _ ek ej]

private theorem split_type (off k : Nat) (p rest : List UInt8) (hs : p.length < 2 ^ 32) :
    splitSections (k + 1) off (frame (1, p) ++ rest) =
      (splitSections k (off + (frame (1, p)).length) rest).map (rawTypeSection off p :: ·) := by
  have hl := uleb_length_le 5 p.length (by decide) (by omega)
  simp only [frame, List.cons_append, List.append_assoc, splitSections]
  rw [uleb?_uleb 5 _ _ hl]
  simp only [List.length_append, List.length_cons, Nat.add_sub_cancel, List.drop_left,
    List.take_left, show ¬ p.length ≥ 2 ^ 32 by omega,
    show ¬ p.length + rest.length < p.length by omega, ↓reduceIte]
  rw [show off + ((Binary.uleb p.length).length + p.length + 1) =
      off + 1 + (Binary.uleb p.length).length + p.length by omega]
  cases splitSections k _ rest <;> rfl

public theorem splitModule_typeSection (p rest : List UInt8) (hs : p.length < 2 ^ 32) :
    splitModule (header ++ frame (1, p) ++ rest) =
      (splitSections rest.length (8 + (frame (1, p)).length) rest).map
        (rawTypeSection 8 p :: ·) := by
  let body := frame (1, p) ++ rest
  have hh : splitModule (header ++ body) = splitSections body.length 8 body := by
    simp only [splitModule, List.length_append]
    simp [header, show ¬ 8 + body.length < 8 by omega]
  rw [List.append_assoc, hh]
  have hl : body.length = ((Binary.uleb p.length).length + p.length + rest.length) + 1 := by
    simp [body, frame]; omega
  rw [hl, split_type _ _ _ _ hs, split_eq _ rest.length _ rest (by omega) (Nat.le_refl _)]

private theorem emits_type {e : Binary.Enc Unit} {p : List UInt8}
    (he : Emits e p) (hs : p.length < 2 ^ 32) : Emits (Binary.sect 1 e) (frame (1, p)) := by
  have hr : Binary.run e = .ok { bytes := p.toArray } := by
    unfold Binary.run; rw [he]; simp; rfl
  simp only [Binary.sect, Binary.sub, hr, pure_bind, List.size_toArray]
  have h := emits_seq (emits_byte 1) (emits_seq (emits_u32 "section size" hs) (emits_bytes p))
  exact h

namespace NumericGroups

open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

public theorem typeSection (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {t : Target.BRecType} {bs : List UInt8} (ht : Fits.recType t) (he : Emits (Binary.recType t) bs)
    (hs : (frameBytes pre post bs).length < 2 ^ 32) :
    Emits (Binary.sect 1 (Binary.vec Binary.recType (pre.map single ++ t :: post.map single)))
      (Binary.Decode.frame (1, frameBytes pre post bs)) ∧
    ∀ (off : Nat) (a : Acc), a.lastRank = none →
      a.known (rawTypeSection off (frameBytes pre post bs)) =
        .ok { a with lastRank := some 0, lastId := 1,
                     m := { a.m with types := pre.map single ++ Norm.recType t :: post.map single } } := by
  obtain ⟨ew, rd⟩ := Binary.Decode.NumericGroups.frame pre post hp hq hn ht he
  refine ⟨emits_type ew hs, ?_⟩
  intro off a ha
  let p := frameBytes pre post bs
  let c : Cursor := { bytes := ⟨p.toArray⟩ }
  have hv := rd c [] (by simp [c]) (by simp [c, Cursor.rest, p])
  have hv' : runPayload (vec recType "recursion group") 1 (rawTypeSection off p).payloadOffset
      ⟨p.toArray⟩ = .ok (pre.map single ++ Norm.recType t :: post.map single) := by
    simp [runPayload, c, p, ByteArray.size, hv]
  have hc := reads_u32 "count" hn c (pre.flatMap sigBytes ++ bs ++ post.flatMap sigBytes)
    (by simp [c]) (by simp [c, Cursor.rest, p, frameBytes, List.append_assoc])
  simp only [c, p, rawTypeSection] at hc hv'
  simp [Acc.known, rawTypeSection, sectionRank, ha, hc, hv']

end NumericGroups
end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
