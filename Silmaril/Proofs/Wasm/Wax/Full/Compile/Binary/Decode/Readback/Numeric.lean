module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs
public import Silmaril.Wasm.Binary.Core.Types
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary.Decode
open NumericGroups
open Silmaril.Wasm.Binary (Seq Vec)
open Silmaril.Wasm.Binary.Core (Forms)

private def octet (t : Wasm.NumType) : UInt8 := Binary.MultiFnFrame.valByte (value t)

private def vectorBytes (ts : List Wasm.NumType) : List UInt8 := Binary.uleb ts.length ++ ts.map octet

private theorem shorthand (s : Signature) :
    sigBytes s = [0x60] ++ vectorBytes s.params ++ vectorBytes s.results := by
  simp [sigBytes, single, Binary.MultiFnFrame.recBytes, Binary.MultiFnFrame.shellRec,
    Binary.MultiFnFrame.vecBytes, vectorBytes, List.flatMap_map, ← List.map_eq_flatMap,
    List.map_map, Function.comp_def]
  rfl

private theorem scalar (n : Wasm.NumType) :
    Emits (Binary.valType (value n)) [octet n] ∧
    Wasm.Binary.Core.NumType [octet n] n ∧ Fits.valType (value n) := by
  cases n with
  | int t =>
    cases t
    · exact ⟨emits_byte 0x7f, .i32, trivial⟩
    · exact ⟨emits_byte 0x7e, .i64, trivial⟩
  | float t =>
    cases t
    · exact ⟨emits_byte 0x7d, .f32, trivial⟩
    · exact ⟨emits_byte 0x7c, .f64, trivial⟩

private theorem vector {α : Type} (f : Wasm.NumType → α) (w : α → Binary.Enc Unit)
    (h : ∀ n, w (f n) = Binary.valType (value n))
    (ts : List Wasm.NumType) (hl : ts.length < 2 ^ 32) :
    Emits (Binary.vec w (ts.map f)) (vectorBytes ts) := by
  have he : Emits (forM (ts.map f) w) (ts.map octet) := by
    clear hl
    induction ts with
    | nil => simpa using emits_pure
    | cons n ts ih => simpa [h] using emits_seq (scalar n).1 ih
  simpa [Binary.vec, vectorBytes] using emits_seq (emits_u32 "vector length" hl) he

private theorem grammar (F : Forms) (ts : List Wasm.NumType) (hl : ts.length < 2 ^ 32) :
    Wasm.Binary.Core.ResultType F (vectorBytes ts) (ts.map .num) := by
  have hv : Seq (Wasm.Binary.Core.ValType F) (ts.map octet) (ts.map .num) := by
    clear hl
    induction ts with
    | nil => exact .nil
    | cons n ts ih => exact .cons (.num (scalar n).2.1) ih
  exact Vec.mk (by simpa using Bridge.uleb_U32 hl) hv

public theorem normal (s : Signature) :
    Norm.recType (single s) = single s ∧ Bridge.toCoreRec (single s) = .ok (coreSingle s) := by
  constructor
  · simp [single, Binary.MultiFnFrame.shellRec, Norm.recType, Norm.subType, Norm.compType, Norm.funcType,
      List.map_map, Function.comp_def]
  · apply Bridge.toCoreRec_eq_ok.mpr
    simp [coreSingle, single, Binary.MultiFnFrame.shellRec, Bridge.toTargetRec, Bridge.mapRes,
      Bridge.toTargetSub, Bridge.toTargetComp, Bridge.toTargetFunc, bind, Except.bind,
      List.map_map, Function.comp_def, value]

public theorem singleton (s : Signature) (hp : s.params.length < 2 ^ 32)
    (hr : s.results.length < 2 ^ 32) :
    Fits.recType (single s) ∧ Emits (Binary.recType (single s)) (sigBytes s) ∧
      (∀ F, Wasm.Binary.Core.RecType F (sigBytes s) (coreSingle s)) ∧
      (sigBytes s).length ≤ 11 + s.params.length + s.results.length := by
  rw [shorthand]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h (t : Wasm.NumType) := (scalar t).2.2
    simp [single, Binary.MultiFnFrame.shellRec, Fits.recType, Fits.subType, Fits.compType,
      Fits.funcType, List.map_map, Function.comp_def, h]
    exact ⟨hp, hr, fun _ _ x _ _ e => e ▸ h x⟩
  · have a := vector (fun n => (none (α := String), value n)) (Binary.valType ·.2)
      (fun _ => rfl) s.params hp
    have b := vector value Binary.valType (fun _ => rfl) s.results hr
    simpa [single, Binary.MultiFnFrame.shellRec, Binary.recType, Binary.subType,
      Binary.describedCompType, Binary.compType, Binary.funcType, List.map_map,
      Function.comp_def] using emits_seq (emits_byte 0x60) (emits_seq a b)
  · intro F
    exact .single (.plain (.func (grammar F s.params hp) (grammar F s.results hr)))
  · have a := uleb_length_le 5 s.params.length (by decide) (by omega)
    have b := uleb_length_le 5 s.results.length (by decide) (by omega)
    simp only [vectorBytes, List.length_append, List.length_singleton, List.length_map]
    omega

private theorem emit_prepend (ss : List Signature) (hs : bounded ss)
    {ts : List Target.BRecType} {bs : List UInt8} (he : Emits (ts.forM Binary.recType) bs) :
    Emits ((ss.map single ++ ts).forM Binary.recType) (ss.flatMap sigBytes ++ bs) := by
  induction ss with
  | nil => exact he
  | cons s ss ih =>
    obtain ⟨hp, hr⟩ := hs s (by simp)
    simpa using emits_seq (singleton s hp hr).2.1 (ih fun a ha => hs a (by simp [ha]))

public theorem frame (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {t : Target.BRecType} {bs : List UInt8} (ht : Fits.recType t) (he : Emits (Binary.recType t) bs) :
    Emits (Binary.vec Binary.recType (pre.map single ++ t :: post.map single))
      (frameBytes pre post bs) ∧
    Reads (vec recType "recursion group") (frameBytes pre post bs)
      (pre.map single ++ Norm.recType t :: post.map single) := by
  let ts := pre.map single ++ t :: post.map single
  have len : ts.length = pre.length + 1 + post.length := by simp [ts]; omega
  have tail : Emits ((post.map single).forM Binary.recType) (post.flatMap sigBytes) := by
    simpa using emit_prepend post hq (ts := []) emits_pure
  have mid : Emits ((t :: post.map single).forM Binary.recType) (bs ++ post.flatMap sigBytes) := by
    simpa using emits_seq he tail
  have e : Emits (Binary.vec Binary.recType ts) (frameBytes pre post bs) := by
    simpa only [Binary.vec, len, frameBytes, List.append_assoc] using
      emits_seq (emits_u32 "vector length" hn) (emit_prepend pre hp mid)
  refine ⟨e, ?_⟩
  have hf : ∀ x ∈ ts, Fits.recType x := by
    intro x hx
    simp only [ts, List.mem_append, List.mem_map, List.mem_cons] at hx
    rcases hx with ⟨s, hs, rfl⟩ | rfl | ⟨s, hs, rfl⟩
    · exact (singleton s (hp s hs).1 (hp s hs).2).1
    · exact ht
    · exact (singleton s (hq s hs).1 (hq s hs).2).1
  obtain ⟨b, ew, rd⟩ := rb_vec Binary.recType recType Norm.recType ts "recursion group"
    (len ▸ hn) (fun x hx => rb_recType x (hf x hx))
  -- The writer started on empty output identifies the existential readback bytes.
  have eq : b = frameBytes pre post bs := by
    have h := (ew {}).symm.trans (e {})
    simpa using congrArg (fun x => x.2.bytes.toList) (Except.ok.inj h)
  simpa [eq, ts, List.map_map, Function.comp_def, (normal _).1] using rd

private theorem core_prepend (ss : List Signature) (hs : bounded ss) {F : Forms}
    {ts : List Wasm.RecType} {bs : List UInt8} (hg : Seq (Wasm.Binary.Core.RecType F) bs ts) :
    Seq (Wasm.Binary.Core.RecType F) (ss.flatMap sigBytes ++ bs) (ss.map coreSingle ++ ts) := by
  induction ss with
  | nil => exact hg
  | cons s ss ih =>
    obtain ⟨hp, hr⟩ := hs s (by simp)
    simpa using Seq.cons ((singleton s hp hr).2.2.1 F) (ih fun a ha => hs a (by simp [ha]))

public theorem frame_core (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {F : Wasm.Binary.Core.Forms} {t : Wasm.RecType} {bs : List UInt8}
    (hg : Wasm.Binary.Core.RecType F bs t) :
    Wasm.Binary.Vec (Wasm.Binary.Core.RecType F) (frameBytes pre post bs)
      (pre.map coreSingle ++ t :: post.map coreSingle) := by
  have tail : Seq (Wasm.Binary.Core.RecType F) (post.flatMap sigBytes) (post.map coreSingle) := by
    simpa using core_prepend post hq (F := F) .nil
  have len : (pre.map coreSingle ++ t :: post.map coreSingle).length =
      pre.length + 1 + post.length := by simp; omega
  have count := Bridge.uleb_U32 hn
  rw [← len] at count
  simpa [frameBytes, len] using Vec.mk count (core_prepend pre hp (.cons hg tail))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups
