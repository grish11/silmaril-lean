module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.TrailThms
import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Overlap
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Parse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Compile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Complete
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms

/-!
The root loop has a named void block. Each child can be bare or wrapped in
another named void block. A bare child shifts all source targets by two.
A wrapper shifts them by three and adds a target at depth two. The first
visible binding wins and each generated back edge stays at depth one.

`recover_iff` checks the entire Core module. `compile_recovered` chooses legal
names by source-block depth. `compile_member` allows arbitrary located names and sites.
The production picker reserves the enclosing labels even with an opaque
`Lower.labelsIn`. No result specifies the exact generated string or scan coverage.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

theorem visible_iff (x : String) (ns : List String) (i : Nat) :
    Visible x ns i ↔ ns.idxOf? x = some i :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.firstBinding x ns i

/-- Pushing a block, loop and if preserves every source target's empty signature. -/
theorem type_targets {α n} {ls : List (List α)} (h : Voids n ls) :
    let pushed := [] :: [] :: [] :: ls
    Voids (n + 1) pushed ∧ pushed[1]? = some [] :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.pushVoid h, rfl⟩

/-- Only the nearest visible binding of a name is selected. -/
theorem depths {ns ls x i y z} (v : Visible x (z :: ns) i)
    (f : Frames ns ls) (fresh : y ∉ z :: ns) :
    let active := none :: some y :: some z :: ls
    active.idxOf? (some x) = some (jump i) ∧ active.idxOf? (some y) = some 1 ∧ jump i ≠ 1 :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.lookupDepth v (.push z y fresh f),
   Lower.Labels.back_edge .., by unfold jump; omega⟩

theorem position_iff (n d i : Nat) : position n d = some i ↔ i < n ∧ d = jump i :=
  locate_iff .base n d i

theorem depth_bound {n p} (s : Scoped n p) : largest p < 3 * (n + depth p.layout) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.span s

theorem restore_slots (c : Slots.Cursor) (h : c.Valid) (p : Tree) :
    let u := Slots.leave c (finish c p.layout)
    u.Valid ∧ u.active = c.active ∧ u.next = c.next + bindings p.layout :=
  GuardedLoops.resume c h p.layout

theorem recognize_iff (c : Slots.Cursor) (h : c.Valid) (n : Nat) (ts : List Target.BInstr) (p : Tree) :
    recognize c n ts = some p ↔ Scoped n p ∧ ts = numeric c p :=
  recognize_at_iff .base c h n ts p

theorem recover_iff (m : Wasm.Module) (p : Tree) :
    recover m = some p ↔ Scoped 1 p ∧ Limits p ∧ m = core p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.exactCore m p

theorem admitted_iff (c : Wasm.Module) (p : Tree) (hf : Limits p) :
    recover c = some p ↔ ∃ m, Member p m ∧ RoundTrip.compileCore m = .ok c :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.admitted c p hf

/-- With no bare frames outside the child, the previous wrapped recursion still holds. -/
theorem wrapped_base (c : Slots.Cursor) (p : Tree) :
    numericAt (.wrapped .base) c p = numeric c p ∧
    instructionsAt (.wrapped .base) c p = instructions c p ∧
      largestAt (.wrapped .base) p = largest p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.uniform c p

/-- The original reader is exactly the restriction to unwrapped children. -/
theorem bare_plan_iff (m : Wasm.Module) (q : Plan) :
    inverse? m = some q ↔ recover m = some (fromPlan q) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.bareAgreement m q

/-- A wrapped child is outside the original grammar. -/
theorem landed_overlap {m p} (h : recover m = some p) :
    inverse? m = if fromPlan p.layout = p then some p.layout else none :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.overlap h

/-- A bare scope leaves the name stack unchanged and consumes one closing brace. -/
theorem bare_cursor {ts : Array LToken} {i : Nat} {ns p body r} (s : Lines ns p body)
    (h : (ts.toList.map (·.tok)).drop i = header ++ (body ++ .rbrace :: r)) :
    let j := i + 9 + body.length + 1
    ∃ bs l, Arm ns p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (Parse.blockInstr ts (64 * ts.size + 57)).run i = .ok (loop bs l, j) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.cursorBare s h

/-- A labelled scope consumes both closing braces and leaves the full continuation. -/
theorem scope_cursor {ts : Array LToken} {i : Nat} {ns p body v x r}
    (ok : Parse.identOrKeyword? v = some x) (s : Lines (x :: ns) p body)
    (h : (ts.toList.map (·.tok)).drop i = opening v ++ (body ++ .rbrace :: .rbrace :: r)) :
    let j := i + 14 + body.length + 2
    ∃ bs z l, Arm (x :: ns) p bs ∧ (ts.toList.map (·.tok)).drop j = r ∧
      (Parse.blockInstr ts (64 * ts.size + 60)).run i = .ok (namedBlock x z l bs, j) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.cursor ok s h

theorem of_script {text p ts} (lexed : lexString text = .ok ts) (s : Script p (ts.toList.map (·.tok))) :
    ∃ m, Accepted text p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.ofScript lexed s

open Fragment.ParseProfile in
/-- Any independently admitted token spelling in the lexical profile. -/
theorem spell_script {ws p} (lex : InProfile ws = true) (s : Script p (ws.map PTok.full ++ [.eof])) :
    ∃ m, Accepted (spell ws) p m := by
  obtain ⟨ts, ok, eq⟩ := full_lex lex
  exact of_script ok (eq.symm ▸ s)

theorem parsed {p} (s : Scoped 1 p) : ∃ m, Accepted (render p) p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.parsed s

/-- No spelling, size, or scan-success hypothesis on lowering. -/
theorem lower_member {p m} (a : Member p m) :
    ∃ t o, Lower.lowerModule m = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Pipeline.toOutput {} m = .ok o ∧ o.payload = payload p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.toOutput a

theorem compile_member {p m} (a : Member p m) (hf : Limits p) : Certified p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.compileTree a hf

theorem compile_recovered {c p} (h : recover c = some p) :
    ∃ m, Accepted (render p) p m ∧ Certified p m ∧ RoundTrip.compileCore m = .ok c := by
  obtain ⟨s, hf, rfl⟩ := (recover_iff ..).mp h
  obtain ⟨m, a⟩ := parsed s
  exact ⟨m, a, compile_member a.member hf, (compile_member a.member hf).compileCore⟩

theorem same_core {p q m n} (a : Certified p m) (b : Certified q n) :
    RoundTrip.compileCore m = RoundTrip.compileCore n ↔ p = q := by
  rw [a.compileCore, b.compileCore, Except.ok.injEq]
  exact ⟨fun eq => Option.some.inj (a.inverse.symm.trans (eq ▸ b.inverse)), congrArg core⟩

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
