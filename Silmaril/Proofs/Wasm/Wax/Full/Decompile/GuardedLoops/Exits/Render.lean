module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.PrinterModule

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

set_option maxRecDepth 8192

theorem unsupported {p m w} (a : Member p m w) :
    fieldRender m = .error "render: this instruction not supported yet" := by
  obtain ⟨x, bs, post, l, _, rfl⟩ := a
  cases w <;> cbv

theorem fallback {m text} : Render.Guarded.module? m = some text ↔
    ∃ w p, Member p m w ∧ Limits p ∧ text = render p w := by
  constructor
  · intro h
    obtain ⟨w, p, a⟩ := Printer.hasMember h
    rw [Printer.onMember a] at h
    split at h <;> try contradiction
    exact ⟨w, p, a, by assumption, (Option.some.inj h).symm⟩
  · rintro ⟨w, p, a, fits, rfl⟩
    rw [Printer.onMember a, ite_eq_left fits]

theorem preserves {m text} (h : fieldRender m = .ok text) : Render.render m = .ok text := by
  unfold fieldRender at h
  unfold Render.render
  rw [h]

theorem outside {m} (h : ¬ ∃ w p, Member p m w ∧ Limits p) : Render.render m = fieldRender m := by
  have no : Render.Guarded.module? m = none := by
    cases e : Render.Guarded.module? m with
    | none => rfl
    | some text =>
      obtain ⟨w, p, a, fits, _⟩ := fallback.mp e
      exact (h ⟨w, p, a, fits⟩).elim
  unfold Render.render fieldRender
  rw [no]; split <;> symm <;> assumption

theorem prints {p m w} (a : Member p m w) (fits : Limits p) :
    Render.render m = .ok (render p w) := by
  have h := unsupported a
  unfold fieldRender at h
  unfold Render.render
  rw [h, Printer.onMember a, ite_eq_left fits]

attribute [local cbv_opaque] String.append

theorem renderPair (name : String) (z s : GuardedLoops.Source.Site) :
    Render.stmts 0 [branchTo name z, GuardedLoops.Source.assignment (.k, s)] =
      .ok ("br_if '" ++ name ++ " k;\nk = n;\n") := by
  cbv
  change Except.ok ("" ++ ("br_if '" ++ name ++ " " ++ "k") ++ ";\n" ++ "k = n;\n") = _
  simp only [String.empty_append, String.append_assoc]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
