module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteCode
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteLocals
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open NumericBody Frame.Wire Wasm.Binaryen.Exe

variable {F : Frame} {name : String} {code : List Wasm.Instr}

theorem arity (hf : Fits F name code) (t : Wasm.IntType) : (F.params t).length < 2 ^ 32 := by
  have h := hf.types
  simp [types, typeEntry] at h
  cases t <;> omega

theorem nameSize (hf : Fits F name code) : name.utf8ByteSize < 2 ^ 32 := by
  have h := hf.exports
  simp [exports] at h
  omega

theorem bodySize (hf : Fits F name code) : (body F code).length < 2 ^ 32 := by
  have h := hf.codes
  simp [codes] at h
  omega

theorem fits_of_sizes {xs ws} (h : Body F.entry (.int F.result) xs ws)
    (ht : 17 + (F.params .i32).length + (F.params .i64).length < 2 ^ 32)
    (he : 8 + name.utf8ByteSize < 2 ^ 32)
    (hc : 12 + 6 * F.locals.length + 11 * (Fold.flattenList xs).length < 2 ^ 32) :
    Fits F name (Fold.flattenList xs) := by
  constructor
  · have x := encU_length_le_five (show (F.params .i32).length < 2 ^ 32 by omega)
    have y := encU_length_le_five (show (F.params .i64).length < 2 ^ 32 by omega)
    simp [types, typeEntry]; omega
  · have x := encU_length_le_five (show name.utf8ByteSize < 2 ^ 32 by omega)
    simp [exports]; omega
  · have x := locals_length F.locals (by omega)
    have y := (expression F.agrees.inputs h).2.2
    have z : (body F (Fold.flattenList xs)).length < 2 ^ 32 := by
      simp only [body, List.length_append]; omega
    have w := encU_length_le_five z
    simp only [codes, List.length_append, List.length_singleton]
    simp only [body, List.length_append] at w ⊢
    omega

private theorem entry (hf : Fits F name code) (t : Wasm.IntType) :
    encRecType (sigRec (F.sig t)) = .ok (typeEntry F t) := by
  rw [encRecType_sigRec_eq _ (by simpa [Frame.sig] using arity hf t)]
  simp [typeEntry, Frame.sig, Function.comp_def, small (n := 1) (by decide)]

private theorem cname (hf : Fits F name code) :
    encExport ⟨name, .func (fidx 0)⟩ = .ok (encU name.utf8ByteSize ++ name.toUTF8.data.toList ++ [0, 0]) := by
  have z : encIdx (fidx 0) = [0] := small (n := 0) (by decide)
  simp only [encExport, (encName_eq_of_lt name (nameSize hf)).1, z, bind, Except.bind]; rfl

private theorem fn (t : Wasm.IntType) : encIdx (tyIdx t) = [(tyNum t).toUInt8] := by
  cases t
  · exact small (n := 0) (by decide)
  · exact small (n := 1) (by decide)

private theorem cbody (hf : Fits F name code) (hl : F.locals.length < 2 ^ 32)
    (he : encExpr code = .ok (expr code)) :
    encCode (F.func code) = .ok (encU (body F code).length ++ body F code) := by
  have size := u32 (bodySize hf)
  unfold body at size ⊢
  have hlen : (F.func code).locals.length < 2 ^ 32 := by simpa [Frame.func] using hl
  rw [encCode, ite_eq_left hlen]
  simp only [Frame.func, enc_locals _ hl, he,
    bind, Except.bind, size, pure, Except.pure]

private theorem vec1 {α} {f : α → Except String (List UInt8)} {a bs} (h : f a = .ok bs) :
    encVec f [a] = .ok (1 :: bs) := by
  simp [encVec, encList, h, encU32, small (n := 1) (by decide), bind, Except.bind, pure, Except.pure]

private theorem ty (hf : Fits F name code) :
    encVec encRecType (F.core name code).types = .ok (types F) := by
  simp [Frame.core, encVec, encList, entry hf, types, encU32, small (n := 2) (by decide),
    bind, Except.bind, pure, Except.pure]

private theorem empty {α} (f : α → Except String (List UInt8)) :
    encVec f [] = .ok (encU 0) := by simp [encVec, encList, encU32, bind, Except.bind, pure, Except.pure]

private theorem skip (tag : UInt8) (bs) : encSection tag 0 bs = .ok [] := rfl

private theorem section_ok (tag : UInt8) {k : Nat} (hk : k ≠ 0) {bs} (hl : bs.length < 2 ^ 32) :
    encSection tag k bs = .ok (framed tag bs) := encSection_eq_of_ne hk hl

private theorem ok_bind {α β} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem canonical_encode {xs ws} (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length < 2 ^ 32) :
    encodeModule? (F.core name (Fold.flattenList xs)) = .ok (canonical F name (Fold.flattenList xs)) := by
  obtain ⟨he, hd, _⟩ := expression F.agrees.inputs h
  let m := F.core name (Fold.flattenList xs)
  have data : Wasm.Binary.Core.codesDataIdxs (m.funcs.map fun f => (f.locals, f.body)) = [] := by
    simp [m, Frame.core, Frame.func, Wasm.Binary.Core.codesDataIdxs, hd]
  have funs : encVec (fun f : Wasm.Func => pure (encIdx f.type)) m.funcs =
      .ok [1, (tyNum F.result).toUInt8] := vec1 (by rw [show (F.func _).type = tyIdx F.result from rfl, fn]; rfl)
  have ex : encVec encExport m.exports = .ok (exports name) := vec1 (cname hf)
  have co : encVec encCode m.funcs = .ok (codes F (Fold.flattenList xs)) := vec1 (cbody hf hl he)
  have hty : encVec encRecType m.types = .ok (types F) := ty hf
  have ok : ((true && !m.data.isEmpty) ||
      (Wasm.Binary.Core.codesDataIdxs (m.funcs.map fun f => (f.locals, f.body))).isEmpty) = true :=
    by rw [data]; simp
  have a := section_ok 1 (k := m.types.length) (by simp [m, Frame.core]) hf.types
  have b := section_ok 3 (k := m.funcs.length) (bs := [1, (tyNum F.result).toUInt8])
    (by simp [m, Frame.core]) (by simp)
  have c := section_ok 7 (k := m.exports.length) (by simp [m, Frame.core]) hf.exports
  have d := section_ok 10 (k := m.funcs.length) (by simp [m, Frame.core]) hf.codes
  have himports : m.imports = [] := rfl
  have hmemories : m.memories = [] := rfl
  have htags : m.tags = [] := rfl
  have hglobals : m.globals = [] := rfl
  have hdata : m.data = [] := rfl
  have htables : m.tables = [] := rfl
  have helems : m.elems = [] := rfl
  have start : m.start = none := rfl
  have zero : encU32 0 = .ok (encU 0) := rfl
  change encodeModule? m = .ok (canonical F name (Fold.flattenList xs))
  unfold encodeModule? encodeModuleWith?
  simp only [ok, ↓reduceIte]
  simp only [hty, funs, ex, co, himports, hmemories, htags, hglobals, hdata, htables, helems,
    start, empty, List.length_nil, zero, ok_bind, a, b, c, d, skip]
  simp [ok_bind, skip, canonical, pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
