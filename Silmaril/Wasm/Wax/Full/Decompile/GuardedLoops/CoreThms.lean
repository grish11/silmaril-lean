module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Parse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Resolve

/-! Core-only entry point. The canonical spelling recovers the plan and the validated module. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

/-- A child consumes its closing brace and leaves the parent's entire suffix. -/
theorem loop_cursor (p : Plan) {ts : Array LToken} {i : Nat} {r : List Token}
    (h : (ts.toList.map (·.tok)).drop i = header ++ (items p ++ .rbrace :: r)) :
    let j := i + 9 + (items p).length + 1
    ∃ bs l, Body p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (Parse.blockInstr ts (64 * ts.size + 57)).run i = .ok (loop bs l, j) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.cursor p h

theorem lexes (p : Plan) :
    ∃ ts, lexString (spelling p) = .ok ts ∧ ts.toList.map (·.tok) = tokens p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.lexes p

theorem of_lex {text p ts} (h : lexString text = .ok ts) (g : ts.toList.map (·.tok) = tokens p) :
    ∃ m, Parsed text p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.ofLex h g

theorem parsed (p : Plan) : ∃ m, Parsed (spelling p) p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.parsed p

open Slots (Cursor leave start)

theorem allocation (c : Cursor) (p : Plan) :
    (finish c p).count = c.count + bindings p ∧ slots c p = List.range' c.next (bindings p) :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.size c p,
   Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.destinations c p⟩

theorem resume (c : Cursor) (h : c.Valid) (q : Plan) :
    let u := leave c (finish c q)
    u.Valid ∧ u.active = c.active ∧ u.next = c.next + bindings q := by
  open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops in
    exact ⟨kept h (validEnd h q).2, rfl, by simp [leave, Cursor.next, (allocation c q).1, Nat.add_assoc]⟩

theorem branch_depths {ls : Resolve.Labels} {d : Nat} (ex : ls.idxOf? (some "e") = some d)
    {x : String} (hx : x ≠ "e") :
    (none :: some x :: ls).idxOf? (some "e") = some (d + 2) ∧
      (none :: some x :: ls).idxOf? (some x) = some 1 :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.levels ex hx

theorem read_iff (c : Cursor) (h : c.Valid) (d : Nat) (ts : List Target.BInstr) (p : Plan) :
    readArm c d ts = some p ↔ ts = arm c d p := by
  open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops in
    exact ⟨sound c d ts p, fun e => e ▸ reads p d h⟩

theorem lower_admitted {p m} (h : Admitted p m) : Lowered p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.lowered h

theorem compile_admitted {p m} (h : Admitted p m) (hf : Fits p) : Compiled p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.complete h hf

theorem canonical (p : Plan) (hf : Fits p) :
    ∃ m, Parsed (spelling p) p m ∧ Compiled p m := by
  obtain ⟨m, h⟩ := parsed p
  exact ⟨m, h, compile_admitted h.admitted hf⟩

theorem inverse_iff (c : Wasm.Module) (p : Plan) :
    inverse? c = some p ↔ Fits p ∧ c = moduleCore p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.inverse c p

theorem compile_recovered {c : Wasm.Module} {p : Plan} (h : inverse? c = some p) :
    ∃ m, Parsed (spelling p) p m ∧ Compiled p m ∧ RoundTrip.compileCore m = .ok c := by
  obtain ⟨hf, rfl⟩ := (inverse_iff ..).mp h
  obtain ⟨m, f, g⟩ := canonical p hf
  exact ⟨m, f, g, g.compileCore⟩

/-- Completeness stated directly in terms of the independently admitted source ASTs. -/
theorem admitted_iff (c : Wasm.Module) (p : Plan) (hf : Fits p) :
    inverse? c = some p ↔ ∃ m, Admitted p m ∧ RoundTrip.compileCore m = .ok c :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.admitted c p hf

theorem same_core {p q a b} (h : Compiled p a) (g : Compiled q b) :
    RoundTrip.compileCore a = RoundTrip.compileCore b ↔ p = q := by
  rw [h.compileCore, g.compileCore, Except.ok.injEq]
  exact ⟨fun eq => Option.some.inj (h.recover.symm.trans (eq ▸ g.recover)), congrArg moduleCore⟩

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
