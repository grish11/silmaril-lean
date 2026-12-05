module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Lowering the handlers lane

The `TryTable`, `Try`, `TryCatch`, `Throw`, `ThrowRef`, `ContNew`, `ContBind`, `Suspend`,
`Resume`, `ResumeThrow`, `ResumeThrowRef` and `Switch` cases of `instruction_desc` in
`src/lib-conversion/to_wasm.ml`, with `on_clause`, `fresh_trycatch_labels` and
`labels_in_list`, and `Ast_utils.lower_trycatch` (`src/lib-wax/ast_utils.ml`) of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

* Exceptions, legacy and new, keep their families. `tryTable` lowers to `try_table`;
  legacy `try_` lowers to the legacy `try … catch … catch_all`; `throw` and `throw_ref`
  lower to themselves. Each catch keeps its kind (`catch`, `catch_ref`, `catch_all`,
  `catch_all_ref`), its tag and its label.
* The structured `try { … } catch { t => { … } … }` has no Wasm instruction of its own.
  It lowers to a `try_table` whose catches branch to a ladder of blocks, one per arm.
  Arm `k`'s block has arm `k`'s entry types as its results, and the arm's body follows
  the block. A `join` block carrying the try's result encloses everything, and normal
  completion of the try body branches to it. The `join` block takes the try's own label
  when it has one. Otherwise, and for the arm blocks, fresh readable labels (`catch`,
  `catch_1`, …, `join`) are chosen to avoid every enclosing label and every label
  defined inside the try (`freshTryLabels`).
* Stack switching instructions lower one to one: operands in order, then the
  instruction with its type and tag immediates and its `on` clauses. `on t -> 'l` keeps
  `t` and `'l`, and `on t -> switch` keeps `t`.
* A label is lowered as upstream's `label ret` does. A branch to the function's own result
  label is emitted as its numeric depth; any other label keeps its name. `Ret` is
  upstream's branch context. Every block construct in every lane must `push` it, so the
  control lane owns it once it is wired in.

The dispatcher passes its recursive callback in `Hooks`; `lower?` is `some` exactly for the
lane's instructions. An `on` node never reaches the lowering, because the elaborator folds
it into the resume it wraps.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Handlers

open Target

/-- Upstream's `ret`: the function's result label with its current depth, and the names of
every enclosing label, innermost first. -/
structure Ret where
  return_ : Option (String × Nat) := none
  labels : List String := []
  deriving Inhabited, Repr

/-- `label ret`: a branch target. -/
def Ret.label (ret : Ret) (l : Ident) : TIdx :=
  match ret.return_ with
  | some (l', d) => if l.desc == l' then .num d else .id l.desc
  | none => .id l.desc

/-- `push ret label`: enter a block. -/
def Ret.push (ret : Ret) (label : Option Ident) : Ret :=
  let return_ := match ret.return_, label with
    | some (l, _), some l' => if l == l'.desc then none else ret.return_.map fun (l, d) => (l, d + 1)
    | some (l, d), none => some (l, d + 1)
    | none, _ => none
  { return_, labels := match label with | some l => l.desc :: ret.labels | none => ret.labels }

/-- The dispatcher's recursive callback. -/
structure Hooks where
  instr : Ret → TypedInstr → LowerM (List TInstr)

/-- `catch` immediates. -/
def lowerCatch (remap : String → String) (ret : Ret) : Catch → Target.Catch Spelling.text
  | .catch t l => .catch (index remap t) (ret.label l)
  | .catchRef t l => .catchRef (index remap t) (ret.label l)
  | .catchAll l => .catchAll (ret.label l)
  | .catchAllRef l => .catchAllRef (ret.label l)

/-- `on_clause`. -/
def lowerOn (remap : String → String) (ret : Ret) : OnClause → Target.OnClause Spelling.text
  | .onLabel t l => .onLabel (index remap t) (ret.label l)
  | .onSwitch t => .onSwitch (index remap t)

/-- `labels_in_list`: every block label defined anywhere in `l`. -/
partial def labelsIn {ι : Type} (l : List (Instr ι)) : List String :=
  l.flatMap go
where
  opt : Option (Instr ι) → List String
    | some i => go i
    | none => []
  lbl : Option Label → List String
    | some l => [l.desc]
    | none => []
  go (i : Instr ι) : List String :=
    match i.desc with
    | .block l _ b | .loop l _ b | .tryTable l _ _ b => lbl l ++ b.desc.flatMap go
    | .while_ l c s b => lbl l ++ go c ++ opt s ++ b.desc.flatMap go
    | .if_ l _ c t e => lbl l ++ go c ++ t.desc.flatMap go ++ ((e.map (·.desc)).getD []).flatMap go
    | .try_ l _ b cs ca =>
      lbl l ++ b.desc.flatMap go ++ cs.flatMap (·.2.desc.flatMap go) ++ ((ca.map (·.desc)).getD []).flatMap go
    | .tryCatch l _ b arms =>
      lbl l ++ b.desc.flatMap go ++ arms.flatMap fun | .mk _ _ _ ab => ab.desc.flatMap go
    | .dispatch ix _ _ arms => go ix ++ arms.flatMap fun (l, b) => l.desc :: b.desc.flatMap go
    | .match_ s arms d => go s ++ arms.flatMap (·.2.desc.flatMap go) ++ d.desc.flatMap go
    | .ifAnnotation _ t e => t.desc.flatMap go ++ ((e.map (·.desc)).getD []).flatMap go
    | .call a l | .tailCall a l => go a ++ l.flatMap go
    | .struct _ fs => fs.flatMap (opt ·.2)
    | .structDesc d fs => fs.flatMap (opt ·.2) ++ go d
    | .set _ _ e | .tee _ e | .labelled _ e | .cast e _ | .test e _ | .nonNull e
    | .structGet e _ | .getDescriptor e | .structDefaultDesc e | .arrayDefault _ e
    | .unOp _ e | .throwRef e | .contNew _ e | .brIf _ e | .on e _ | .brTable _ e
    | .brOnNull _ e | .brOnNonNull _ e | .brOnCast _ _ e | .brOnCastFail _ _ e => go e
    | .castDesc a _ b | .brOnCastDescEq _ _ a b | .brOnCastDescEqFail _ _ a b
    | .structSet a _ b | .array _ a b | .arraySegment _ _ a b | .arrayGet a b
    | .binOp _ a b => go a ++ go b
    | .arraySet a b c | .select a b c => go a ++ go b ++ go c
    | .arrayFixed _ l | .contBind _ _ l | .suspend _ l | .resume _ _ l | .resumeThrow _ _ _ l
    | .resumeThrowRef _ _ l | .switch _ _ l | .throw _ l | .sequence l => l.flatMap go
    | .let_ _ e | .return_ e | .br _ e => opt e
    | _ => []

/-- The `k`-th name tried for a fresh label: `base`, then `base1`, `base2`, … -/
def candidate (base : String) (k : Nat) : String :=
  if k = 0 then base else base ++ toString k

/-- The first candidate not in `used`, trying `fuel` of them. Upstream's search is
unbounded; `used.length + 1` candidates always contain a fresh one, and
`freshTryLabels` uses that fuel. -/
def pickFresh (used : List String) (base : String) : Nat → Nat → Option String
  | 0, _ => none
  | fuel + 1, k =>
    let n := candidate base k
    if n ∈ used then pickFresh used base fuel (k + 1) else some n

/-- Fresh names for the arm blocks, each added to `used` once chosen. -/
def freshArms (base : Nat → String) : List String → Nat → Nat → Option (List String × List String)
  | used, _, 0 => some ([], used)
  | used, i, n + 1 => do
    let name ← pickFresh used (base i) (used.length + 1) 0
    let (rest, used') ← freshArms base (name :: used) (i + 1) n
    return (name :: rest, used')

/-- The arm-block base names: `catch`, then `catch_1`, `catch_2`, … -/
def armBase (i : Nat) : String := if i = 0 then "catch" else s!"catch_{i}"

/-- `fresh_trycatch_labels`: `n` arm labels and a `join` label, distinct from each other
and from `avoid`. -/
def freshTryLabels (avoid : List String) (n : Nat) : Option (List String × String) := do
  let (arms, used) ← freshArms armBase avoid 0 n
  let join ← pickFresh used "join" (used.length + 1) 0
  return (arms, join)

/-- Run with the Wax-to-Wasm local names restored afterwards: a block scopes its `let`s. -/
def scopedLocals {α : Type} (k : LowerM α) : LowerM α := do
  let saved := (← get).locals
  let r ← k
  modify fun s => { s with locals := saved }
  return r

/-- The no-result function type of a block entered with nothing on the stack. -/
def resultsOnly (rs : List ValType) : FuncType := ⟨[], rs⟩

section
variable (h : Hooks)

/-- A block body in a pushed context, its locals scopedLocals. -/
def lowerBody (ret : Ret) (body : List TypedInstr) : LowerM (List TInstr) :=
  scopedLocals do return (← body.mapM (h.instr ret)).flatten

def lowerOps (ret : Ret) (ops : List TypedInstr) : LowerM (List TInstr) := do
  return (← ops.mapM (h.instr ret)).flatten

/-- `lower_trycatch`: the structured `try` as a `try_table` and a block ladder. -/
def lowerTryCatch (ret : Ret) (label : Option Label) (typ : FuncType)
    (body : List TypedInstr) (arms : List (TryCatchArm Annot)) : LowerM (List TInstr) := do
  let remap := (← read).info.remap
  let armBodies := arms.map fun | .mk _ _ _ b => b.desc
  let avoid := label.toList.map (·.desc) ++ labelsIn (body ++ armBodies.flatten)
  let (armNames, joinName) ← match freshTryLabels (avoid ++ ret.labels) arms.length with
    | some r => pure r
    | none => throw "no fresh label for a structured try"
  let join : Ident := label.getD ⟨joinName, ⟨0, 0⟩⟩
  let armLabels : List Ident := armNames.map (⟨·, ⟨0, 0⟩⟩)
  -- Contexts from the outside in: `join`, then the arm blocks last to first.
  let rJoin := ret.push (some join)
  let ctxs := (armLabels.reverse.foldl (fun (acc : List Ret) l => (acc.headD rJoin).push (some l) :: acc) []).reverse
  -- `ctxs[j]` is inside arm block `n-1-j`; the innermost is inside arm block 0.
  let rInner := ctxs.getLastD rJoin
  let catches := (arms.zip armLabels).map fun
    | (.mk (some t) false _ _, l) => Catch.catch t l
    | (.mk (some t) true _ _, l) => .catchRef t l
    | (.mk none false _ _, l) => .catchAll l
    | (.mk none true _ _, l) => .catchAllRef l
  let tbody ← lowerBody h (rInner.push none) body
  let tryTable : TInstr :=
    .tryTable none (blockType remap typ) (catches.map (lowerCatch remap rInner)) tbody
  let mut inner : List TInstr := [tryTable, .br (rInner.label join)]
  -- Wrap arm `k`'s block around `inner`, then append arm `k`'s body; the body runs in the
  -- context of the next block out.
  let n := arms.length
  for ((arm, l), k) in (arms.zip armLabels).zipIdx do
    let .mk _ _ types b := arm
    let outer := if k + 1 < n then ctxs[n - 2 - k]! else rJoin
    let code ← lowerBody h outer b.desc
    inner := [(.block (some l.desc) (blockType remap (resultsOnly types)) inner : TInstr)] ++ code
  return [.block (some join.desc) (blockType remap typ) inner]

/-- The handlers lane of the lowering: `some` for the instructions it owns. -/
def lower? (ret : Ret) (i : TypedInstr) : Option (LowerM (List TInstr)) :=
  match i.desc with
  | .tryTable label typ catches blk => some do
    let remap := (← read).info.remap
    let body ← lowerBody h (ret.push label) blk.desc
    return [.tryTable (label.map (·.desc)) (blockType remap typ)
      (catches.map (lowerCatch remap ret)) body]
  | .try_ label typ blk catches catchAll => some do
    let remap := (← read).info.remap
    let r := ret.push label
    let body ← lowerBody h r blk.desc
    let catches' ← catches.mapM fun (t, b) => do return (index remap t, ← lowerBody h r b.desc)
    let catchAll' ← catchAll.mapM fun b => lowerBody h r b.desc
    return [.try (label.map (·.desc)) (blockType remap typ) body catches' catchAll']
  | .tryCatch label typ blk arms => some (lowerTryCatch h ret label typ blk.desc arms)
  | .throw tag args => some do
    return (← lowerOps h ret args) ++ [.throw (index (← read).info.remap tag)]
  | .throwRef v => some do return (← h.instr ret v) ++ [.throwRef]
  | .contNew ct f => some do return (← h.instr ret f) ++ [.contNew (index (← read).info.remap ct)]
  | .contBind src dst args => some do
    let remap := (← read).info.remap
    return (← lowerOps h ret args) ++ [.contBind (index remap src) (index remap dst)]
  | .suspend tag args => some do
    return (← lowerOps h ret args) ++ [.suspend (index (← read).info.remap tag)]
  | .resume ct hs args => some do
    let remap := (← read).info.remap
    return (← lowerOps h ret args) ++ [.resume (index remap ct) (hs.map (lowerOn remap ret))]
  | .resumeThrow ct tag hs args => some do
    let remap := (← read).info.remap
    return (← lowerOps h ret args) ++
      [.resumeThrow (index remap ct) (index remap tag) (hs.map (lowerOn remap ret))]
  | .resumeThrowRef ct hs args => some do
    let remap := (← read).info.remap
    return (← lowerOps h ret args) ++ [.resumeThrowRef (index remap ct) (hs.map (lowerOn remap ret))]
  | .switch ct tag args => some do
    let remap := (← read).info.remap
    return (← lowerOps h ret args) ++ [.switch (index remap ct) (index remap tag)]
  | .on .. => some (throw "an `on` clause reached the lowering unfolded")
  | _ => none

end

/-! ## Reading immediates back

Used to state that the immediate mapping loses nothing but source locations
(`Lower.Handlers.Thms`). -/

/-- A name read back from a symbolic index, at no location. -/
def readId : TIdx → Option Ident
  | .id s => some ⟨s, ⟨0, 0⟩⟩
  | .num _ => none

def readCatch : Target.Catch Spelling.text → Option Catch
  | .catch t l => return .catch (← readId t) (← readId l)
  | .catchRef t l => return .catchRef (← readId t) (← readId l)
  | .catchAll l => return .catchAll (← readId l)
  | .catchAllRef l => return .catchAllRef (← readId l)

def readOn : Target.OnClause Spelling.text → Option OnClause
  | .onLabel t l => return .onLabel (← readId t) (← readId l)
  | .onSwitch t => return .onSwitch (← readId t)

/-- An identifier with its location dropped. -/
def eraseId (x : Ident) : Ident := ⟨x.desc, ⟨0, 0⟩⟩

def eraseCatch : Catch → Catch
  | .catch t l => .catch (eraseId t) (eraseId l)
  | .catchRef t l => .catchRef (eraseId t) (eraseId l)
  | .catchAll l => .catchAll (eraseId l)
  | .catchAllRef l => .catchAllRef (eraseId l)

def eraseOn : OnClause → OnClause
  | .onLabel t l => .onLabel (eraseId t) (eraseId l)
  | .onSwitch t => .onSwitch (eraseId t)

end Silmaril.Wasm.Wax.Full.Lower.Handlers
