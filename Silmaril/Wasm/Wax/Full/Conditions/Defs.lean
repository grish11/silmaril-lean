module

public import Silmaril.Wasm.Wax.Full.Preprocess.Defs

@[expose] public section

/-! # Configurations of open conditionals

The configuration model behind `Pipeline.checkConfigurations`, following upstream
`Cond_solver` (`src/lib-wasm/cond_solver.ml`, `wax` v0.3.0, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) and the exhaustive `Cond_plan`.

Upstream decides which configurations exist with a theory BDD whose atoms are:
* a boolean variable;
* a string variable compared with a constant by `=`/`!=` (the `Eq` theory: a value
  equals at most one constant, and may equal none);
* a version variable compared with a constant by `=`, `!=`, `<`, `<=`, `>`, `>=` (the
  `Leq` theory: a linear order that knows only the order of the constants, so it is
  **dense**: `v > (1, 0, 0) && v < (1, 0, 1)` is satisfiable, as is `v < (0, 0, 0)`).

Constant comparisons fold. `=`/`!=` between two non-literal sub-conditions is `iff`/`xor`.
Everything else is ill-formed, an error (`report_ill_formed`), as is a variable used at
two kinds.

A configuration here is a **region** per variable: a truth value; for a string, one of
its constants or "other"; for a version, one of the `2n + 1` regions of the dense order
its `n` constants cut (each constant, the gap below each, the gap above the last). Every
atom's value depends only on the regions (`Conditions.Thms`), and every combination of
regions is a consistent configuration upstream, since the theories are per variable. So
enumerating combinations gives exactly upstream's consistent configurations, the
`Cond_plan` exhaustive runs, without needing a `-D` value for each: a gap with no integer
inside, which upstream still explores, is explored here too.

A configuration is applied by rewriting every open condition to a constant
(`.and []` or `.or []`) and specializing. Upstream stops exploring after 4096 runs
(`Cond_plan.max_runs`) and warns. Here more than 4096 combinations is a resource exit,
reported as unsupported, never a truncated check.
-/

namespace Silmaril.Wasm.Wax.Full.Conditions

/-! ## Kinds, constants and ill-formed conditions -/

inductive Kind where
  | bool | string | version
  deriving DecidableEq, Repr, Inhabited

def Kind.name : Kind → String
  | .bool => "boolean" | .string => "string" | .version => "version"

/-- What the conditions say about one variable: its kind and the constants it is
compared with. -/
structure VarInfo where
  kind : Kind
  strings : List (List UInt8) := []
  versions : List (Int × Int × Int) := []
  deriving Repr, Inhabited

abbrev Vars := List (String × VarInfo)

/-- Record a use of `x` at `k` (with a constant), or upstream's error. -/
def use (vs : Vars) (x : String) (k : Kind) (s : Option (List UInt8) := none)
    (v : Option (Int × Int × Int) := none) : Except String Vars :=
  match vs.lookup x with
  | some i =>
    if i.kind != k then .error s!"Variable ${x} is used with inconsistent types."
    else .ok (vs.map fun (y, j) => if y == x then
      (y, { j with strings := j.strings ++ s.toList, versions := j.versions ++ v.toList }) else (y, j))
  | none => .ok (vs ++ [(x, { kind := k, strings := s.toList, versions := v.toList })])

def isLiteral : Cond → Bool
  | .version .. | .string _ => true
  | _ => false

/-- `to_bdd` as a well-formedness pass: the variables, their kinds and constants. -/
partial def scan (vs : Vars) : Cond → Except String Vars
  | .var v => use vs v.desc .bool
  | .and l | .or l => l.foldlM scan vs
  | .not c => scan vs c
  | .string _ | .version .. => .error "This condition should be a boolean."
  | .cmp op a b =>
    match a, b with
    | .var v, .version x y z | .version x y z, .var v => use vs v.desc .version (v := some (x, y, z))
    | .var v, .string s | .string s, .var v =>
      if op == .eq || op == .ne then use vs v.desc .string (s := some s.desc)
      else .error "Strings can only be compared with = or <> in a condition."
    | .version .., .version .. => .ok vs
    | .string _, .string _ =>
      if op == .eq || op == .ne then .ok vs
      else .error "Strings can only be compared with = or <> in a condition."
    | _, _ =>
      if (op == .eq || op == .ne) && !isLiteral a && !isLiteral b then do scan (← scan vs a) b
      else .error "This comparison in a condition is not supported."

/-! ## Regions -/

/-- A variable's region in a configuration. For a version with sorted distinct
constants `c₀ < … < cₙ₋₁`, region `2i + 1` is `cᵢ` and region `2i` the gap below `cᵢ`
(region `2n` is above `cₙ₋₁`). -/
inductive Region where
  | bool (b : Bool)
  | string (s : Option (List UInt8))
  | version (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Insertion of a version into a sorted list without duplicates. -/
def insertVersion (v : Int × Int × Int) : List (Int × Int × Int) → List (Int × Int × Int)
  | [] => [v]
  | c :: cs => match compareVersion v c with
    | .lt => v :: c :: cs
    | .eq => c :: cs
    | .gt => c :: insertVersion v cs

/-- The sorted distinct constants of a version variable. -/
def sortedVersions (vs : List (Int × Int × Int)) : List (Int × Int × Int) :=
  vs.foldl (fun acc v => insertVersion v acc) []

/-- The regions of a variable. -/
def regions (i : VarInfo) : List Region :=
  match i.kind with
  | .bool => [.bool false, .bool true]
  | .string => (i.strings.eraseDups.map (.string ∘ some)) ++ [.string none]
  | .version => (List.range (2 * (sortedVersions i.versions).length + 1)).map .version

/-- How a version region compares with constant `c`: the region's points all compare
the same way with every constant (`Conditions.Thms`). -/
def compareRegion (cs : List (Int × Int × Int)) (k : Nat) (c : Int × Int × Int) : Ordering :=
  match cs.findIdx? (compareVersion · c == .eq) with
  | none => .eq  -- unreachable: every constant is in `cs`
  | some j =>
    if k % 2 == 1 then compare (k / 2) j
    else if k / 2 ≤ j then .lt else .gt

/-! ## Evaluating a condition in a configuration -/

abbrev Config := List (String × Region)

def cmpBool (op : CmpOp) (a b : Bool) : Bool := if op == .eq then a == b else a != b

/-- A condition's value in a configuration (well-formed conditions; `scan` first). -/
partial def eval (vs : Vars) (ρ : Config) : Cond → Bool
  | .var v => match ρ.lookup v.desc with | some (.bool b) => b | _ => false
  | .and l => l.all (eval vs ρ)
  | .or l => l.any (eval vs ρ)
  | .not c => !eval vs ρ c
  | .string _ | .version .. => false
  | .cmp op a b =>
    let ver (v : Located String) (o : CmpOp) (x : Int × Int × Int) : Bool :=
      match ρ.lookup v.desc, vs.lookup v.desc with
      | some (.version k), some i => o.applyOrder (compareRegion (sortedVersions i.versions) k x)
      | _, _ => false
    let str (v : Located String) (o : CmpOp) (s : List UInt8) : Bool :=
      match ρ.lookup v.desc with
      | some (.string r) => if o == .eq then r == some s else r != some s
      | _ => false
    match a, b with
    | .var v, .version x y z => ver v op (x, y, z)
    | .version x y z, .var v => ver v op.swap (x, y, z)
    | .var v, .string s => str v op s.desc
    | .string s, .var v => str v op.swap s.desc
    | .version x1 y1 z1, .version x2 y2 z2 => op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2))
    | .string s1, .string s2 => if op == .eq then s1.desc == s2.desc else s1.desc != s2.desc
    | _, _ => cmpBool op (eval vs ρ a) (eval vs ρ b)

/-- Every combination of the variables' regions, at most `cap` of them. -/
def configurations (vs : Vars) (cap : Nat := 4096) : Except Nat (List Config) :=
  let n := vs.foldl (fun acc (_, i) => acc * (regions i).length) 1
  if n > cap then .error n
  else .ok <| vs.foldr (fun (x, i) acc => (regions i).flatMap fun r => acc.map ((x, r) :: ·)) [[]]

/-! ## Rewriting a module's open conditions -/

section
variable (g : Cond → Cond)

partial def mapInstr : Instr Loc → Instr Loc
  | .mk d info hints => .mk (mapDesc d) info hints
where
  mi (i : Instr Loc) : Instr Loc := mapInstr i
  mo (i : Option (Instr Loc)) : Option (Instr Loc) := i.map mapInstr
  ml (is : List (Instr Loc)) : List (Instr Loc) := is.map mapInstr
  mb (b : Located (List (Instr Loc))) : Located (List (Instr Loc)) := ⟨b.desc.map mapInstr, b.loc⟩
  mbo (b : Option (Located (List (Instr Loc)))) : Option (Located (List (Instr Loc))) :=
    b.map fun b => ⟨b.desc.map mapInstr, b.loc⟩
  mlab (l : List (Ident × Located (List (Instr Loc)))) : List (Ident × Located (List (Instr Loc))) :=
    l.map fun (x, b) => (x, ⟨b.desc.map mapInstr, b.loc⟩)
  marms (l : List (MatchPattern × Located (List (Instr Loc)))) :
      List (MatchPattern × Located (List (Instr Loc))) :=
    l.map fun (p, b) => (p, ⟨b.desc.map mapInstr, b.loc⟩)
  mfields (l : List (Ident × Option (Instr Loc))) : List (Ident × Option (Instr Loc)) :=
    l.map fun (x, e) => (x, e.map mapInstr)
  mtc (l : List (TryCatchArm Loc)) : List (TryCatchArm Loc) :=
    l.map fun | .mk t r ts b => .mk t r ts ⟨b.desc.map mapInstr, b.loc⟩
  mapDesc : InstrDesc Loc → InstrDesc Loc
    | .block x0 x1 x2 => .block x0 x1 (mb x2)
    | .loop x0 x1 x2 => .loop x0 x1 (mb x2)
    | .while_ x0 x1 x2 x3 => .while_ x0 (mi x1) (mo x2) (mb x3)
    | .if_ x0 x1 x2 x3 x4 => .if_ x0 x1 (mi x2) (mb x3) (mbo x4)
    | .tryTable x0 x1 x2 x3 => .tryTable x0 x1 x2 (mb x3)
    | .try_ x0 x1 x2 x3 x4 => .try_ x0 x1 (mb x2) (mlab x3) (mbo x4)
    | .tryCatch x0 x1 x2 x3 => .tryCatch x0 x1 (mb x2) (mtc x3)
    | .unreachable => .unreachable
    | .nop => .nop
    | .hole => .hole
    | .null => .null
    | .get x0 => .get x0
    | .path x0 x1 => .path x0 x1
    | .set x0 x1 x2 => .set x0 x1 (mi x2)
    | .tee x0 x1 => .tee x0 (mi x1)
    | .call x0 x1 => .call (mi x0) (ml x1)
    | .tailCall x0 x1 => .tailCall (mi x0) (ml x1)
    | .labelled x0 x1 => .labelled x0 (mi x1)
    | .char x0 => .char x0
    | .string x0 x1 => .string x0 x1
    | .int x0 => .int x0
    | .float x0 => .float x0
    | .cast x0 x1 => .cast (mi x0) x1
    | .castDesc x0 x1 x2 => .castDesc (mi x0) x1 (mi x2)
    | .test x0 x1 => .test (mi x0) x1
    | .nonNull x0 => .nonNull (mi x0)
    | .struct x0 x1 => .struct x0 (mfields x1)
    | .structDefault x0 => .structDefault x0
    | .structDesc x0 x1 => .structDesc (mi x0) (mfields x1)
    | .structDefaultDesc x0 => .structDefaultDesc (mi x0)
    | .structGet x0 x1 => .structGet (mi x0) x1
    | .getDescriptor x0 => .getDescriptor (mi x0)
    | .structSet x0 x1 x2 => .structSet (mi x0) x1 (mi x2)
    | .array x0 x1 x2 => .array x0 (mi x1) (mi x2)
    | .arrayDefault x0 x1 => .arrayDefault x0 (mi x1)
    | .arrayFixed x0 x1 => .arrayFixed x0 (ml x1)
    | .arraySegment x0 x1 x2 x3 => .arraySegment x0 x1 (mi x2) (mi x3)
    | .arrayGet x0 x1 => .arrayGet (mi x0) (mi x1)
    | .arraySet x0 x1 x2 => .arraySet (mi x0) (mi x1) (mi x2)
    | .binOp x0 x1 x2 => .binOp x0 (mi x1) (mi x2)
    | .unOp x0 x1 => .unOp x0 (mi x1)
    | .let_ x0 x1 => .let_ x0 (mo x1)
    | .br x0 x1 => .br x0 (mo x1)
    | .brIf x0 x1 => .brIf x0 (mi x1)
    | .brTable x0 x1 => .brTable x0 (mi x1)
    | .dispatch x0 x1 x2 x3 => .dispatch (mi x0) x1 x2 (mlab x3)
    | .match_ x0 x1 x2 => .match_ (mi x0) (marms x1) (mb x2)
    | .brOnNull x0 x1 => .brOnNull x0 (mi x1)
    | .brOnNonNull x0 x1 => .brOnNonNull x0 (mi x1)
    | .brOnCast x0 x1 x2 => .brOnCast x0 x1 (mi x2)
    | .brOnCastFail x0 x1 x2 => .brOnCastFail x0 x1 (mi x2)
    | .brOnCastDescEq x0 x1 x2 x3 => .brOnCastDescEq x0 x1 (mi x2) (mi x3)
    | .brOnCastDescEqFail x0 x1 x2 x3 => .brOnCastDescEqFail x0 x1 (mi x2) (mi x3)
    | .throw x0 x1 => .throw x0 (ml x1)
    | .throwRef x0 => .throwRef (mi x0)
    | .contNew x0 x1 => .contNew x0 (mi x1)
    | .contBind x0 x1 x2 => .contBind x0 x1 (ml x2)
    | .suspend x0 x1 => .suspend x0 (ml x1)
    | .resume x0 x1 x2 => .resume x0 x1 (ml x2)
    | .resumeThrow x0 x1 x2 x3 => .resumeThrow x0 x1 x2 (ml x3)
    | .resumeThrowRef x0 x1 x2 => .resumeThrowRef x0 x1 (ml x2)
    | .switch x0 x1 x2 => .switch x0 x1 (ml x2)
    | .on x0 x1 => .on (mi x0) x1
    | .return_ x0 => .return_ (mo x0)
    | .sequence x0 => .sequence (ml x0)
    | .select x0 x1 x2 => .select (mi x0) (mi x1) (mi x2)
    | .ifAnnotation x0 x1 x2 => .ifAnnotation (g x0) (mb x1) (mbo x2)


def mapAttr (a : Attribute) : Attribute :=
  { a with value := a.value.map (mapInstr g), guard := a.guard.map fun c => ⟨g c.desc, c.loc⟩ }

def mapDecl (d : Located ImportDecl) : Located ImportDecl :=
  ⟨{ d.desc with attributes := d.desc.attributes.map (mapAttr g) }, d.loc⟩

/-- Rewrite every condition of a module: conditional fields, attribute guards and
statement-level conditionals, at any depth. -/
partial def mapModule (m : Module Loc) : Module Loc :=
  m.map fun f => ⟨mapField f.desc, f.loc⟩
where
  mapField : ModuleField Loc → ModuleField Loc
    | .func n t s (l, b) a => .func n t s (l, b.map (mapInstr g)) (a.map (mapAttr g))
    | .global n mu t i a => .global n mu t (mapInstr g i) (a.map (mapAttr g))
    | .tag n t s a => .tag n t s (a.map (mapAttr g))
    | .memory n at_ l p sh d a =>
      .memory n at_ l p sh (d.map fun x => { x with offset := mapInstr g x.offset }) (a.map (mapAttr g))
    | .data n md i a =>
      .data n (match md with | .passive => .passive | .active x o => .active x (mapInstr g o)) i
        (a.map (mapAttr g))
    | .table n at_ r l i a => .table n at_ r l (i.map (mapInstr g)) (a.map (mapAttr g))
    | .elem n r md i a =>
      .elem n r (match md with | .passive => .passive | .active x o => .active x (mapInstr g o))
        (i.map (mapInstr g)) (a.map (mapAttr g))
    | .import_ md d => .import_ md (mapDecl g d)
    | .importGroup md ds => .importGroup md (ds.map (mapDecl g))
    | .conditional c th el =>
      .conditional (g c) ⟨mapModule th.desc, th.loc⟩ (el.map fun e => ⟨mapModule e.desc, e.loc⟩)
    | f => f

end

/-- The constant form of a condition's value: `.and []` is true, `.or []` false. -/
def constCond (b : Bool) : Cond := if b then .and [] else .or []

/-- `m` with every open condition replaced by its value in configuration `ρ`. -/
def apply (vs : Vars) (ρ : Config) (m : Module Loc) : Module Loc :=
  mapModule (fun c => constCond (eval vs ρ c)) m

end Silmaril.Wasm.Wax.Full.Conditions
