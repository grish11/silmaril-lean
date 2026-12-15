module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Validate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Core
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Function

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

variable {F : Frame} {xs : List Fold.Term} {ws : List (Instr Loc)}

theorem compile (name : String) (h : Body F.entry (.int F.result) xs ws) {p : Module Loc}
    (hl : relocModule Loc.dummy p = F.ast name ws) :
    let m := F.core name (Fold.flattenList xs)
    ∃ lowered out, Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
      Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m := by
  obtain ⟨A, B, L, rfl, ha, hb, hp, he⟩ := locate hl
  obtain ⟨ds, js, body, eq, hd, hs, plain, bb, hr, hc⟩ := grammar h _ _ _ he
  have lo := lower F name A B L ha hb hp body plain (lowers name A B L hp eq hd hs)
  obtain ⟨out, res, eo⟩ := resolve name hr
  have proj := project F name hc
  rw [← eo] at proj
  refine ⟨_, out, lo, res, ?_, proj, ?_, ?_⟩
  · have hv (cd) : Pipeline.validate cd out = .ok () := by
      simp only [Pipeline.validate, eo, validate F name cd hs hr]
    have hm : Pipeline.moduleOptions {} = {} := rfl
    have ho : Pipeline.resolveOptions {} = {} := rfl
    simp only [Pipeline.toOutput, hm, ho, lo, res, Except.mapError, bind, Except.bind, hv]
    rfl
  · simp only [Bridge.validateCore?, proj]
    exact Wasm.Validation.validate?_isSome_iff.mpr (valid name h)
  · simp only [RoundTrip.compileCore, lo, bind, Except.bind, res, proj]
    rfl

theorem roundTrip (name : String) (h : Body F.entry (.int F.result) xs ws) :
    let m := F.core name (Fold.flattenList xs)
    let ast := F.ast name ws
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p lowered out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m := by
  obtain ⟨text, p, hr, hp, hb, hl⟩ := parse name h
  obtain ⟨lo, out, hc⟩ := compile name h hl
  exact ⟨valid name h, decompile name h, text, p, lo, out, hr, hp, hb, hl, hc⟩

theorem pipeline (name : String) (h : Body F.entry (.int F.result) xs ws) :
    let m := F.core name (Fold.flattenList xs)
    RoundTrip.pipeline m = .ok m := by
  obtain ⟨_, hd, _, _, _, _, hr, hp, _, _, _, _, _, _, _, hc⟩ := roundTrip name h
  simp only [RoundTrip.pipeline, RoundTrip.sourcePrefix, hd, bind, Except.bind, Except.mapError,
    hr, hp, hc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
