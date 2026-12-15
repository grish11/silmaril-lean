module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

set_option maxRecDepth 8192

theorem unsupported {p m w} (a : Member p m w) :
    Render.render m = .error "render: this instruction not supported yet" := by
  obtain ⟨x, bs, post, l, _, rfl⟩ := a
  cases w <;> cbv

attribute [local cbv_opaque] String.append

theorem renderPair (name : String) (z s : GuardedLoops.Source.Site) :
    Render.stmts 0 [branchTo name z, GuardedLoops.Source.assignment (.k, s)] =
      .ok ("br_if '" ++ name ++ " k;\nk = n;\n") := by
  cbv
  change Except.ok ("" ++ ("br_if '" ++ name ++ " " ++ "k") ++ ";\n" ++ "k = n;\n") = _
  simp only [String.empty_append, String.append_assoc]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
