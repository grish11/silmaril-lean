module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Core

/-! Compose the actual located parse, lowering, validated resolution and Core projection. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
open Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack
open Silmaril.Wasm.Wax.Full.Decompile

private theorem noConds (xs : List Row) : Pipeline.openConds (xs.map row) = [] := by
  have h (g : Cond → StateM (List Cond) Cond) :
      Conditions.mapLocatedFieldsM g (xs.map row) = pure (xs.map row) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [Conditions.mapLocatedFieldsM, row, Conditions.mapLocatedFieldM, Conditions.mapFieldM, ih]
  simp [Pipeline.openConds, Conditions.collect, Conditions.mapModuleM, h]; rfl

private theorem named {sp : Resolve.Space} {N : Nat} (hn : N ≠ 0)
    (h : sp.toList = (List.range N).map (some ∘ Convert.typeName)) : Resolve.named sp ≠ [] := by
  cases N with
  | zero => contradiction
  | succ n =>
    simp [Resolve.named, h, List.range_eq_range', List.range'_succ, List.zipIdx_cons]

public theorem stages (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    ∃ s p names, Stages pre post hs s p names := by
  obtain ⟨_, hb, s, p, hr, hp, he⟩ := Source.checked_readback pre post hs
  obtain ⟨xs, hx, hn⟩ := rows he
  obtain ⟨rs, env, fs, es, ht, he1, he2, _, he3⟩ := name_erasure pre post
  have hl : Lower.lowerModule p = .ok { fields := rs.map .types } := hx ▸ lowered hn ht
  obtain ⟨names, hnames, ho⟩ := resolved rs env pre post fs es he1 he3
  obtain ⟨hw, _, hv⟩ := module_readback pre post hs
  have hfront : frontEnd {} s.toUTF8 = .ok p := by
    change parseBytes s.toUTF8 = .ok p at hp
    unfold frontEnd; rw [hp]; rfl
  have hout : Pipeline.toOutput {} p = .ok (output pre post names) := by
    have hm : Pipeline.moduleOptions {} = {} := rfl
    have hres : Pipeline.resolveOptions {} = {} := rfl
    simp [Pipeline.toOutput, hm, hres, hl, ho, Pipeline.validate, hv,
      Except.mapError, bind, Except.bind, output, pure, Except.pure]
  refine ⟨s, p, names, hb, hr, hp, he, hfront, hout, hnames ▸ named (by omega) he2, ?_, hw, ?_⟩
  · have hc : Pipeline.openConds p = [] := hx ▸ noConds xs
    simp only [Pipeline.compile, hfront, Except.mapError, bind, Except.bind, hc, List.isEmpty_nil,
      ↓reduceIte, hout]
  · simp [RoundTrip.compileCore, hl, ho, project pre post hs, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
