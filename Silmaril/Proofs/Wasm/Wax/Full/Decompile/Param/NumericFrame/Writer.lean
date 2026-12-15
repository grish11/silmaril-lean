module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Closed
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Function
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterCode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterFrame
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterNames
import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody
open Frame.Wire Binary.MultiFnFrame

variable {F : Frame} {name : String} {xs : List Fold.Term} {ws : List (Instr Loc)}

private theorem written (h : Body F.entry (.int F.result) xs ws)
    (hf : Frame.Wire.Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000)
    {b text p out}
    (path : Frame.FromBytes b (F.core name (Fold.flattenList xs)) (F.ast name ws) text p out) :
    Written F name (Fold.flattenList xs) text out := by
  obtain ⟨A, B, L, rfl, ha, hb, hp, he⟩ := locate path.relocate
  obtain ⟨ds, js, body, eq, hd, hs, plain, bb, hr, hc⟩ := grammar h _ _ _ he
  have lo := lower F name A B L ha hb hp body plain (lowers name A B L hp eq hd hs)
  have res := resolve_named name hr
  have eo := path.output
  have hm : Pipeline.moduleOptions {} = {} := rfl
  have ho : Pipeline.resolveOptions {} = {} := rfl
  simp only [Pipeline.toOutput, hm, ho, lo, res, Except.mapError, bind, Except.bind] at eo
  let o : Target.Output := { payload := payload F name bb, metadata := { names := F.generatedNames } }
  have same : o = out := by
    split at eo
    · cases eo
    · exact Except.ok.inj eo
  subst out
  let code := Fold.flattenList xs
  obtain ⟨frag, emit⟩ := writer_expr hs hr hc
  have sh := shell F name bb
  have fit := fits F name bb hf (by omega)
  have strip := stripped F name bb code
  have hints : ∀ c ∈ (payload F name bb).code, Binary.hasHints c.body = false ∧
      Target.attachHints [] c.body = .ok c.body := by
    simpa [payload] using Binary.CoreGrammar.Frag.hintFree frag
  have bare := moduleBytes_shell sh (.cons emit .nil) hints fit
  rw [strip] at bare
  have write (hn : NamesFit F) : Binary.outputBytes o = .ok ⟨(named F name code).toArray⟩ := by
    have hw := outputBytes_named_shell sh (.cons emit .nil) hints fit (emit_names hn)
    rw [strip] at hw
    exact hw
  refine ⟨rfl, bare, write, ?_, ?_⟩
  · intro hn
    rw [OneFuncWriter.compile_of_parse path.utf8 (closed name A B L eq hd hs), path.output]
    simp only [bind, Except.bind, write hn, Except.mapError]
    rfl
  · intro hn
    obtain ⟨ex, data, _⟩ := Frame.Wire.expression F.agrees.inputs h
    have expr_ok : ∀ e, Bridge.toCoreInstrs bb = .ok e →
        Wasm.Binary.Core.Expr .all (expr code) e := by
      intro e ht
      cases Except.ok.inj (hc.symm.trans ht)
      exact Wasm.Binaryen.Exe.encExpr_sound ex
    have enc := named_encodes sh fit path.project (.cons expr_ok .nil)
      (by simpa [Frame.core, Frame.func] using data) hn
    rw [strip] at enc
    exact (F.decode_iff _ _ _).mpr ⟨by simpa [named] using enc, hl⟩

theorem roundTrip_iff (h : Body F.entry (.int F.result) xs ws)
    (hf : Frame.Wire.Fits F name (Fold.flattenList xs)) (b : ByteArray) :
    let code := Fold.flattenList xs
    (∃ text p out, Frame.FromBytes b (F.core name code) (F.ast name ws) text p out ∧
      Written F name code text out) ↔
      Wasm.Binary.Core.Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 := by
  constructor
  · rintro ⟨_, _, _, path, _⟩
    exact (F.decode_iff _ _ _).mp path.decode
  · intro ok
    obtain ⟨s, p, out, path⟩ := (Frame.fromBytes_iff name h b).mpr ok
    exact ⟨s, p, out, path, written h hf ok.2 path⟩

theorem canonical_roundTrip (h : Body F.entry (.int F.result) xs ws)
    (hf : Frame.Wire.Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000)
    (hn : NamesFit F) :
    let code := Fold.flattenList xs
    let src : ByteArray := ⟨(canonical F name code).toArray⟩
    let dst : ByteArray := ⟨(named F name code).toArray⟩
    ∃ text p out, Frame.FromBytes src (F.core name code) (F.ast name ws) text p out ∧
      Binary.moduleBytes out.payload = .ok src ∧ Pipeline.compile {} text.toUTF8 = .ok dst ∧
      Wasm.Binary.Core.Decode.decodeModule dst = .ok (F.core name code) := by
  obtain ⟨s, p, out, path, _⟩ := Frame.Wire.from_canonical h hf hl
  have w := written h hf hl path
  exact ⟨s, p, out, path, w.bare, w.compile hn, w.readback hn⟩

theorem default_fixed_iff (h : Body F.entry (.int F.result) xs ws)
    (hf : Frame.Wire.Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000)
    (hn : NamesFit F) (b : ByteArray) :
    let code := Fold.flattenList xs
    (∃ text p out, Frame.FromBytes b (F.core name code) (F.ast name ws) text p out ∧
      Pipeline.compile {} text.toUTF8 = .ok b) ↔ b = ⟨(named F name code).toArray⟩ := by
  constructor
  · rintro ⟨_, _, _, path, same⟩
    exact Except.ok.inj (same.symm.trans ((written h hf hl path).compile hn))
  · rintro rfl
    obtain ⟨_, _, _, _, _, _, hd⟩ := canonical_roundTrip h hf hl hn
    obtain ⟨s, p, o, path, w⟩ := (roundTrip_iff h hf _).mpr ((F.decode_iff _ _ _).mp hd)
    exact ⟨s, p, o, path, w.compile hn⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
