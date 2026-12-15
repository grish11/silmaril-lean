module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.TrailThms
import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Render
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Overlap
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Parse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Compile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Complete
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.CoreThms
import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms

/-!
The root and every child can be bare or wrapped in a named void block.
The arm may end in the step alone in any scope. A conditional exit can
precede any remaining statements. It must select a visible source block.
The continuation keeps the same source trail and slot cursor. Only a branch
immediately before the shared step is represented as `.exit`.
A bare child shifts all source targets by two.
A wrapper shifts them by three and adds a target at depth two. The first
visible binding wins and each generated back edge stays at depth one.

`recover_root_iff` checks the entire Core module. `compile_root` chooses legal
names by source-block depth. `compile_member` allows arbitrary located names and sites.
`render_roundtrip` covers production printing of every bounded member. The
source-only fallback runs only after a field error. It does not select a
decompilation strategy for an arbitrary Core module.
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

/-- With zero targets and no descendants the maximum defaults to zero. -/
theorem depth_bound {n p} (s : Scoped n p) : largest p < max 1 (3 * (n + depth p.layout)) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.span s

theorem restore_slots (c : Slots.Cursor) (h : c.Valid) (p : Tree) :
    let u := Slots.leave c (finish c p.layout)
    u.Valid ∧ u.active = c.active ∧ u.next = c.next + bindings p.layout :=
  GuardedLoops.resume c h p.layout

theorem recognize_iff (c : Slots.Cursor) (h : c.Valid) (n : Nat) (ts : List Target.BInstr) (p : Tree) :
    recognize c n ts = some p ↔ Scoped n p ∧ ts = numeric c p :=
  recognize_at_iff .base c h n ts p

/-- Omitting the branch does not change the step's active slot or back edge. -/
theorem step_only_iff (t : Trail) (c : Slots.Cursor) (n a : Nat) :
    recognizeAt t c n (updateOnly a) = some .step ↔ a = c.active :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.stepOnly t c n a

/-- Inserting a branch adds exactly one source-target obligation and allocates no slots. -/
theorem prepend_exit (n i : Nat) (q : Tree) :
    let p := Tree.prependExit i q
    (Scoped n p ↔ i < n ∧ Scoped n q) ∧ p.layout = q.layout ∧
      armWords n p = branchWords n i ++ armWords n q := by
  by_cases h : q = .step <;> simp [Tree.prependExit, h, Scoped, ScopedWith, Tree.layout, armWords]

/-- The remainder is read in the same context. A step alone preserves the terminal form. -/
theorem branch_prefix_iff (t : Trail) (c : Slots.Cursor) (n d : Nat) (ts : List Target.BInstr) (p : Tree) :
    recognizeAt t c n (.localGet 1 :: .brIf d :: ts) = some p ↔
      ∃ i q, i < n ∧ d = t.distance i ∧ recognizeAt t c n ts = some q ∧ Tree.prependExit i q = p := by
  simp [recognizeAt, Option.bind_eq_some_iff, locate_iff, and_assoc, ← exists_and_left]

/-- The generated conditional, back edge and absent targets cannot be source exits. -/
theorem reject_branch_prefix (t : Trail) (c : Slots.Cursor) (n d : Nat) (ts : List Target.BInstr)
    (h : ∀ i < n, d ≠ t.distance i) : recognizeAt t c n (.localGet 1 :: .brIf d :: ts) = none := by
  refine Option.eq_none_iff_forall_not_mem.mpr fun p hp => ?_
  obtain ⟨i, _, hi, eq, _⟩ := (branch_prefix_iff ..).mp hp
  exact h i hi eq

theorem exit_to_iff (t : Trail) (c : Slots.Cursor) (n a d i : Nat) :
    recognizeAt t c n (terminal a d) = some (.exit i) ↔ a = c.active ∧ i < n ∧ d = t.distance i :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.exitTo t c n a d i

/-- Generated frames and the function itself cannot supply a missing source target. -/
theorem no_source_exit (t : Trail) (c : Slots.Cursor) (a d : Nat) :
    recognizeAt t c 0 (terminal a d) = none :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.noTarget t c a d

/-- The outer opcode determines the root shape before recognition starts. -/
theorem recover_root_iff (c : Wasm.Module) (w : Root) (p : Tree) :
    recoverRoot c = some (w, p) ↔ Scoped w.arity p ∧ Limits p ∧ c = core p w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.exactRoot c w p

theorem read_root_iff (w : Root) (c : Wasm.Module) (p : Tree) :
    readRoot w c = some p ↔ recoverRoot c = some (w, p) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.selects w c p

theorem admitted_root_iff (w : Root) (c : Wasm.Module) (p : Tree) (hf : Limits p) :
    recoverRoot c = some (w, p) ↔ ∃ m, Member p m w ∧ RoundTrip.compileCore m = .ok c :=
  (read_root_iff ..).symm.trans (Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.admitted w c p hf)

/-- In the previous profile every terminal has an exit iff the initial scope is nonempty. -/
theorem exit_last_iff {n p} (s : RequiredExits n p) : p.exitLast ↔ 0 < n :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.oldTerminals s

theorem scoped_of_required {n p} (s : RequiredExits n p) : Scoped n p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.optional s

/-- The exact exit-last subgrammar of the broader profile. -/
theorem scoped_exit_last_iff {n p} (s : Scoped n p) : p.exitLast ↔ RequiredExits n p ∧ 0 < n := by
  have old := Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.required s
  exact ⟨fun h => ⟨old h, (exit_last_iff (old h)).mp h⟩, fun g => (exit_last_iff g.1).mpr g.2⟩

theorem recover_iff (m : Wasm.Module) (p : Tree) :
    recover m = some p ↔ Scoped 1 p ∧ Limits p ∧ m = core p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.exactCore m p

theorem admitted_iff (c : Wasm.Module) (p : Tree) (hf : Limits p) :
    recover c = some p ↔ ∃ m, Member p m ∧ RoundTrip.compileCore m = .ok c :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.admitted .wrapped c p hf

/-- With no bare frames outside the child, the previous wrapped recursion still holds. -/
theorem wrapped_base (c : Slots.Cursor) (p : Tree) :
    numericAt (.wrapped .base) c p = numeric c p ∧
    instructionsAt (.wrapped .base) c p = instructions c p ∧
      largestAt (.wrapped .base) p = largest p :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.uniform c p

/-- The original reader requires a wrapped root, bare children and an exit in every arm. -/
theorem bare_plan_iff (m : Wasm.Module) (q : Plan) :
    inverse? m = some q ↔ recover m = some (fromPlan q) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.bareAgreement m q

/-- A wrapped child is outside the original grammar. -/
theorem landed_overlap {m p} (h : recover m = some p) :
    inverse? m = if fromPlan p.layout = p then some p.layout else none :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.overlap h

/-- A bare root lies outside the original grammar even with wrapped descendants. -/
theorem bare_root_disjoint {c p} (h : recoverRoot c = some (.bare, p)) : inverse? c = none := by
  cases e : inverse? c with
  | none => rfl
  | some q => have := (read_root_iff ..).mp ((bare_plan_iff c q).mp e); simp [h] at this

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

theorem of_script {text p ts w} (lexed : lexString text = .ok ts) (s : Script p (ts.toList.map (·.tok)) w) :
    ∃ m, Accepted text p m w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.ofScript lexed s

open Fragment.ParseProfile in
/-- Any independently admitted token spelling in the lexical profile. -/
theorem spell_script {ws p w} (lex : InProfile ws = true) (s : Script p (ws.map PTok.full ++ [.eof]) w) :
    ∃ m, Accepted (spell ws) p m w := by
  obtain ⟨ts, ok, eq⟩ := full_lex lex
  exact of_script ok (eq.symm ▸ s)

/-- Production can print both ordinary statements in source order. -/
theorem render_exit_copy (name : String) (z s : Source.Site) :
    Render.stmts 0 [branchTo name z, Source.assignment (.k, s)] =
      .ok ("br_if '" ++ name ++ " k;\nk = n;\n") :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.renderPair name z s

/-- The original field printer still rejects the stepped while. -/
theorem field_render_member_error {p m w} (a : Member p m w) :
    fieldRender m = .error "render: this instruction not supported yet" :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.unsupported a

/-- The source-only fallback accepts exactly the bounded grammar. -/
theorem render_fallback_iff {m text} : Render.Guarded.module? m = some text ↔
    ∃ w p, Member p m w ∧ Limits p ∧ text = render p w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.fallback

theorem render_preserves {m text} (h : fieldRender m = .ok text) : Render.render m = .ok text :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.preserves h

theorem render_outside {m} (h : ¬ ∃ w p, Member p m w ∧ Limits p) : Render.render m = fieldRender m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.outside h

theorem render_member {p m w} (a : Member p m w) (fits : Limits p) :
    Render.render m = .ok (render p w) :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.prints a fits

theorem member_scoped {p m w} (a : Member p m w) : Scoped w.arity p := by
  obtain ⟨_, _, _, _, g, _⟩ := a
  exact Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.scopeRoot g

theorem parsed_root (w : Root) {p} (s : Scoped w.arity p) : ∃ m, Accepted (render p w) p m w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.parsed w s

theorem parsed {p} (s : Scoped 1 p) : ∃ m, Accepted (render p) p m :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.parsed .wrapped s

/-- No spelling, size, or scan-success hypothesis on lowering. -/
theorem lower_member {p m w} (a : Member p m w) :
    ∃ t o, Lower.lowerModule m = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Pipeline.toOutput {} m = .ok o ∧ o.payload = payload p w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.toOutput a

theorem compile_member {p m w} (a : Member p m w) (hf : Limits p) : Certified p m w :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.compileTree a hf

theorem compile_root {c w p} (h : recoverRoot c = some (w, p)) :
    ∃ m, Accepted (render p w) p m w ∧ Certified p m w ∧ RoundTrip.compileCore m = .ok c := by
  obtain ⟨s, hf, rfl⟩ := (recover_root_iff ..).mp h
  obtain ⟨m, a⟩ := parsed_root w s
  exact ⟨m, a, compile_member a.member hf, (compile_member a.member hf).compileCore⟩

/-- Production prints the canonical spelling. Both parsers and default lowering
recover the same validated Core as the original located module. -/
theorem render_roundtrip {p m w} (a : Member p m w) (fits : Limits p) :
    Render.render m = .ok (render p w) ∧ Certified p m w ∧
      ∃ m', Accepted (render p w) p m' w ∧ Certified p m' w := by
  have c := compile_member a fits
  obtain ⟨m', src, cert, _⟩ := compile_root ((read_root_iff ..).mp c.inverse)
  exact ⟨render_member a fits, c, m', src, cert⟩

theorem compile_recovered {c p} (h : recover c = some p) :
    ∃ m, Accepted (render p) p m ∧ Certified p m ∧ RoundTrip.compileCore m = .ok c :=
  compile_root ((read_root_iff ..).mp h)

theorem same_root_core {w v p q m n} (a : Certified p m w) (b : Certified q n v) :
    RoundTrip.compileCore m = RoundTrip.compileCore n ↔ (w, p) = (v, q) := by
  rw [a.compileCore, b.compileCore, Except.ok.injEq]
  have h := (read_root_iff ..).mp a.inverse
  have g := (read_root_iff ..).mp b.inverse
  exact ⟨fun eq => Option.some.inj (h.symm.trans (eq ▸ g)), congrArg (fun z : Root × Tree => core z.2 z.1)⟩

theorem same_core {p q m n} (a : Certified p m) (b : Certified q n) :
    RoundTrip.compileCore m = RoundTrip.compileCore n ↔ p = q := by
  rw [a.compileCore, b.compileCore, Except.ok.injEq]
  exact ⟨fun eq => Option.some.inj (a.inverse.symm.trans (eq ▸ b.inverse)), congrArg (fun p => core p)⟩

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
