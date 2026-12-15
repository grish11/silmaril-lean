module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBinary.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.Model
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

private theorem project {name : String} {f : LCFn} (ht : LCTyped [(name, f)]) :
    Bridge.toCoreModule (lcOutput [(name, f)]).payload =
      .ok (lcMod [(name, f)], { tableInit := [] }) := by
  have hc := toCore_lcBcode (nf := 1) (by decide) f (ht.callsBelow List.mem_cons_self)
  exact toCoreModule_multiPayload [(name, f.toM)] (fun _ => lcBcode f) (fun _ => lcCode f)
    (by simp) (fun _ _ => hc)

variable {name : String} {t : Wasm.IntType} {nl : Nat} {code : List Wasm.Instr}
  {xs : List Fold.Term} {ws : List (Instr Loc)}

theorem binary_roundTrip (bound : 2 + nl < 2 ^ 32)
    (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    let m := binaryModule name t nl code
    let ast := binaryAst name t nl ws
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m := by
  obtain ⟨f, ht, hm, ha⟩ := binary_model bound h
  rw [← hm, ← ha]
  let fs := [(name, f)]
  have hn : (fs.map Prod.fst).Nodup := by simp [fs]
  have hl : fs.length < 2 ^ 32 := by simp [fs]
  have hc := (lcTyped_iff fs).mp ht
  have valid := lcMod_valid fs hl hn hc
  obtain ⟨text, p, hr, hp, hloc⟩ := CExprLCall.parseBytes_render_lcAst fs
  have hs : SameUpToLoc p (lcAst fs) := by
    rw [← hloc, SameUpToLoc, relocModule_relocModule]
  have proj : Bridge.toCoreModule (lcOutput fs).payload =
      .ok (lcMod fs, { tableInit := [] }) := project ht
  refine ⟨valid, decompile_lcMod fs hl hn hc, text, p, lcOutput fs, hr, hp, hp, hloc,
    pipeline_lcAst_total fs ht hn p hs, proj, ?_, ?_⟩
  · simp only [Bridge.validateCore?, proj]
    exact Wasm.Validation.validate?_isSome_iff.mpr valid
  · have lo := lowerModule_lcAst_total fs hn hc p hs
    have res := resolve_lcFns fs (fun _ h => ht.callsBelow h)
    simp only [RoundTrip.compileCore, lo, bind, Except.bind, res, proj]
    rfl

theorem binary_pipeline (bound : 2 + nl < 2 ^ 32)
    (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    RoundTrip.pipeline (binaryModule name t nl code) = .ok (binaryModule name t nl code) := by
  obtain ⟨_, hd, _, _, _, hr, hp, _, _, _, _, _, hc⟩ := binary_roundTrip bound h
  simp only [RoundTrip.pipeline, RoundTrip.sourcePrefix, hd, bind, Except.bind, Except.mapError,
    hr, hp, hc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary
