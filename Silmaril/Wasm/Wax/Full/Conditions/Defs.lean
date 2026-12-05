module

public import Silmaril.Wasm.Wax.Full.Preprocess.Defs
public import Std.Data.HashSet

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
its `n` distinct constants cut (each constant, the gap just below each, above them all).

What is checked, at the level of atoms (`Conditions.Thms`): every value of a variable
lies in one of its regions, which compares with every constant as the value does. So the
region combinations cover every assignment of values, and a gap with no integer inside
is covered without a `-D` value for it.

What is argued, not checked: that every combination is also consistent for upstream's
solver (its theories are per variable, and `Leq` is dense), so no combination
explores a world upstream would not.

Combinations are not runs. Upstream's exhaustive `Cond_plan` makes one run per
reachable side of each conditional it meets, deduplicated by seed; many combinations
give the same guard outcomes. `configurations` keeps one combination per distinct vector
of guard outcomes (over every open condition, reachable or not), which is what decides
the specialization. That count is not shown to equal upstream's run count.

A configuration is applied by rewriting every open condition to a constant (`.and []`
or `.or []`) and specializing. There are two resource exits, reported as unsupported,
never a truncated check:
- more than 262144 region combinations to enumerate;
- more than 4096 distinct guard outcomes.

Upstream instead stops Phase A of its plan after 4096 runs and warns (Phase B's
forced runs are not counted against that limit). Neither exit claims to be at the same
point as upstream's truncation: a module with many guard outcomes but few reachable
runs is accepted there and reported here.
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

/-- A version variable's region among its constants, in the dense order upstream's
`Leq` theory decides: a constant itself, the gap just below a constant (above the next
smaller one), or above them all. -/
inductive VRegion where
  | below (c : Int × Int × Int)
  | at (c : Int × Int × Int)
  | above
  deriving DecidableEq, Repr, Inhabited

/-- A variable's region in a configuration. -/
inductive Region where
  | bool (b : Bool)
  | string (s : Option (List UInt8))
  | version (r : VRegion)
  deriving DecidableEq, Repr, Inhabited

/-- The regions of a version variable with constants `cs`. -/
def versionRegions (cs : List (Int × Int × Int)) : List VRegion :=
  let cs := cs.eraseDups
  cs.map .below ++ cs.map .at ++ [.above]

/-- The regions of a string variable with constants `cs`. -/
def stringRegions (cs : List (List UInt8)) : List (Option (List UInt8)) :=
  cs.eraseDups.map some ++ [none]

/-- The regions of a variable. -/
def regions (i : VarInfo) : List Region :=
  match i.kind with
  | .bool => [.bool false, .bool true]
  | .string => (stringRegions i.strings).map .string
  | .version => (versionRegions i.versions).map .version

/-- How every value of a version region compares with constant `c` (`Conditions.Thms`):
the gap below `c₀` lies under every constant `≥ c₀` and over every constant `< c₀`. -/
def compareRegion (r : VRegion) (c : Int × Int × Int) : Ordering :=
  match r with
  | .below c₀ => if compareVersion c₀ c == .gt then .gt else .lt
  | .at c₀ => compareVersion c₀ c
  | .above => .gt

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
      match ρ.lookup v.desc with
      | some (.version r) => o.applyOrder (compareRegion r x)
      | _ => false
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

/-- Why the exploration stopped. -/
inductive Exit where
  /-- More region combinations than `budget` to enumerate. -/
  | budget (combinations : Nat)
  /-- More distinct guard outcomes than `cap`. -/
  | cap (outcomes : Nat)
  deriving Repr, Inhabited

/-- The region combination numbered `k` (mixed radix over the variables' regions). -/
def decode (vs : Vars) (k : Nat) : Config :=
  (vs.foldl (fun (acc, k) (x, i) =>
    let rs := regions i
    (acc ++ [(x, rs[k % rs.length]!)], k / rs.length)) ([], k)).1

/-- The configurations to type: one region combination per distinct vector of guard
outcomes (`conds` evaluated in order). Region combinations giving the same outcomes give
the same specialization, so one stands for all. At most `budget` combinations are
enumerated and at most `cap` distinct outcome vectors kept; past either, a resource
exit. -/
def configurations (vs : Vars) (conds : List Cond) (cap : Nat := 4096) (budget : Nat := 262144) :
    Except Exit (List Config) := Id.run do
  let n := vs.foldl (fun acc (_, i) => acc * (regions i).length) 1
  if n > budget then return .error (.budget n)
  let mut seen : Std.HashSet (List Bool) := {}
  let mut out : Array Config := #[]
  for k in [0:n] do
    let ρ := decode vs k
    let v := conds.map (eval vs ρ)
    if seen.contains v then continue
    seen := seen.insert v
    out := out.push ρ
    if out.size > cap then return .error (.cap out.size)
  return .ok out.toList

/-! ## The module's open conditions: one traversal

`mapModuleM` visits every condition of a module, in source order: conditional fields at
any depth, attribute guards (and attribute values), and statement-level conditionals in
function bodies, global initializers, segment offsets and initializers, and table
initializers. The pipeline collects the open conditions with it (`collect`) and applies a
configuration with it (`apply`), so the two cannot disagree on which conditions there
are. -/

section
variable {M : Type → Type} [Monad M] (g : Cond → M Cond)

partial def mapInstrM : Instr Loc → M (Instr Loc)
  | .mk d info hints => do return .mk (← mapDesc d) info hints
where
  mi (i : Instr Loc) : M (Instr Loc) := mapInstrM i
  mo (i : Option (Instr Loc)) : M (Option (Instr Loc)) := i.mapM mapInstrM
  ml (is : List (Instr Loc)) : M (List (Instr Loc)) := is.mapM mapInstrM
  mb (b : Located (List (Instr Loc))) : M (Located (List (Instr Loc))) := do
    return ⟨← b.desc.mapM mapInstrM, b.loc⟩
  mbo (b : Option (Located (List (Instr Loc)))) : M (Option (Located (List (Instr Loc)))) :=
    b.mapM fun b => do return ⟨← b.desc.mapM mapInstrM, b.loc⟩
  mlab (l : List (Ident × Located (List (Instr Loc)))) : M (List (Ident × Located (List (Instr Loc)))) :=
    l.mapM fun (x, b) => do return (x, ⟨← b.desc.mapM mapInstrM, b.loc⟩)
  marms (l : List (MatchPattern × Located (List (Instr Loc)))) :
      M (List (MatchPattern × Located (List (Instr Loc)))) :=
    l.mapM fun (p, b) => do return (p, ⟨← b.desc.mapM mapInstrM, b.loc⟩)
  mfields (l : List (Ident × Option (Instr Loc))) : M (List (Ident × Option (Instr Loc))) :=
    l.mapM fun (x, e) => do return (x, ← e.mapM mapInstrM)
  mtc (l : List (TryCatchArm Loc)) : M (List (TryCatchArm Loc)) :=
    l.mapM fun | .mk t r ts b => do return .mk t r ts ⟨← b.desc.mapM mapInstrM, b.loc⟩
  mapDesc : InstrDesc Loc → M (InstrDesc Loc)
    | .block x0 x1 x2 => return .block x0 x1 (← mb x2)
    | .loop x0 x1 x2 => return .loop x0 x1 (← mb x2)
    | .while_ x0 x1 x2 x3 => return .while_ x0 (← mi x1) (← mo x2) (← mb x3)
    | .if_ x0 x1 x2 x3 x4 => return .if_ x0 x1 (← mi x2) (← mb x3) (← mbo x4)
    | .tryTable x0 x1 x2 x3 => return .tryTable x0 x1 x2 (← mb x3)
    | .try_ x0 x1 x2 x3 x4 => return .try_ x0 x1 (← mb x2) (← mlab x3) (← mbo x4)
    | .tryCatch x0 x1 x2 x3 => return .tryCatch x0 x1 (← mb x2) (← mtc x3)
    | .unreachable => return .unreachable
    | .nop => return .nop
    | .hole => return .hole
    | .null => return .null
    | .get x0 => return .get x0
    | .path x0 x1 => return .path x0 x1
    | .set x0 x1 x2 => return .set x0 x1 (← mi x2)
    | .tee x0 x1 => return .tee x0 (← mi x1)
    | .call x0 x1 => return .call (← mi x0) (← ml x1)
    | .tailCall x0 x1 => return .tailCall (← mi x0) (← ml x1)
    | .labelled x0 x1 => return .labelled x0 (← mi x1)
    | .char x0 => return .char x0
    | .string x0 x1 => return .string x0 x1
    | .int x0 => return .int x0
    | .float x0 => return .float x0
    | .cast x0 x1 => return .cast (← mi x0) x1
    | .castDesc x0 x1 x2 => return .castDesc (← mi x0) x1 (← mi x2)
    | .test x0 x1 => return .test (← mi x0) x1
    | .nonNull x0 => return .nonNull (← mi x0)
    | .struct x0 x1 => return .struct x0 (← mfields x1)
    | .structDefault x0 => return .structDefault x0
    | .structDesc x0 x1 => return .structDesc (← mi x0) (← mfields x1)
    | .structDefaultDesc x0 => return .structDefaultDesc (← mi x0)
    | .structGet x0 x1 => return .structGet (← mi x0) x1
    | .getDescriptor x0 => return .getDescriptor (← mi x0)
    | .structSet x0 x1 x2 => return .structSet (← mi x0) x1 (← mi x2)
    | .array x0 x1 x2 => return .array x0 (← mi x1) (← mi x2)
    | .arrayDefault x0 x1 => return .arrayDefault x0 (← mi x1)
    | .arrayFixed x0 x1 => return .arrayFixed x0 (← ml x1)
    | .arraySegment x0 x1 x2 x3 => return .arraySegment x0 x1 (← mi x2) (← mi x3)
    | .arrayGet x0 x1 => return .arrayGet (← mi x0) (← mi x1)
    | .arraySet x0 x1 x2 => return .arraySet (← mi x0) (← mi x1) (← mi x2)
    | .binOp x0 x1 x2 => return .binOp x0 (← mi x1) (← mi x2)
    | .unOp x0 x1 => return .unOp x0 (← mi x1)
    | .let_ x0 x1 => return .let_ x0 (← mo x1)
    | .br x0 x1 => return .br x0 (← mo x1)
    | .brIf x0 x1 => return .brIf x0 (← mi x1)
    | .brTable x0 x1 => return .brTable x0 (← mi x1)
    | .dispatch x0 x1 x2 x3 => return .dispatch (← mi x0) x1 x2 (← mlab x3)
    | .match_ x0 x1 x2 => return .match_ (← mi x0) (← marms x1) (← mb x2)
    | .brOnNull x0 x1 => return .brOnNull x0 (← mi x1)
    | .brOnNonNull x0 x1 => return .brOnNonNull x0 (← mi x1)
    | .brOnCast x0 x1 x2 => return .brOnCast x0 x1 (← mi x2)
    | .brOnCastFail x0 x1 x2 => return .brOnCastFail x0 x1 (← mi x2)
    | .brOnCastDescEq x0 x1 x2 x3 => return .brOnCastDescEq x0 x1 (← mi x2) (← mi x3)
    | .brOnCastDescEqFail x0 x1 x2 x3 => return .brOnCastDescEqFail x0 x1 (← mi x2) (← mi x3)
    | .throw x0 x1 => return .throw x0 (← ml x1)
    | .throwRef x0 => return .throwRef (← mi x0)
    | .contNew x0 x1 => return .contNew x0 (← mi x1)
    | .contBind x0 x1 x2 => return .contBind x0 x1 (← ml x2)
    | .suspend x0 x1 => return .suspend x0 (← ml x1)
    | .resume x0 x1 x2 => return .resume x0 x1 (← ml x2)
    | .resumeThrow x0 x1 x2 x3 => return .resumeThrow x0 x1 x2 (← ml x3)
    | .resumeThrowRef x0 x1 x2 => return .resumeThrowRef x0 x1 (← ml x2)
    | .switch x0 x1 x2 => return .switch x0 x1 (← ml x2)
    | .on x0 x1 => return .on (← mi x0) x1
    | .return_ x0 => return .return_ (← mo x0)
    | .sequence x0 => return .sequence (← ml x0)
    | .select x0 x1 x2 => return .select (← mi x0) (← mi x1) (← mi x2)
    | .ifAnnotation x0 x1 x2 => return .ifAnnotation (← g x0) (← mb x1) (← mbo x2)

def mapAttrM (a : Attribute) : M Attribute := do
  return { a with value := ← a.value.mapM (mapInstrM g)
                  guard := ← a.guard.mapM fun c => do return ⟨← g c.desc, c.loc⟩ }

def mapDeclM (d : Located ImportDecl) : M (Located ImportDecl) := do
  return ⟨{ d.desc with attributes := ← d.desc.attributes.mapM (mapAttrM g) }, d.loc⟩

/-- Visit (and rewrite) every condition of a module, in source order. -/
partial def mapModuleM (m : Module Loc) : M (Module Loc) :=
  m.mapM fun f => do return ⟨← mapField f.desc, f.loc⟩
where
  attrs (a : List Attribute) : M (List Attribute) := a.mapM (mapAttrM g)
  mode (md : DataMode Loc) : M (DataMode Loc) := match md with
    | .passive => pure .passive
    | .active x o => do return .active x (← mapInstrM g o)
  emode (md : ElemMode Loc) : M (ElemMode Loc) := match md with
    | .passive => pure .passive
    | .active x o => do return .active x (← mapInstrM g o)
  mapField : ModuleField Loc → M (ModuleField Loc)
    | .func n t s (l, b) a => do return .func n t s (l, ← b.mapM (mapInstrM g)) (← attrs a)
    | .global n mu t i a => do return .global n mu t (← mapInstrM g i) (← attrs a)
    | .tag n t s a => do return .tag n t s (← attrs a)
    | .memory n at_ l p sh d a => do
      return .memory n at_ l p sh (← d.mapM fun x => do return { x with offset := ← mapInstrM g x.offset })
        (← attrs a)
    | .data n md i a => do return .data n (← mode md) i (← attrs a)
    | .table n at_ r l i a => do return .table n at_ r l (← i.mapM (mapInstrM g)) (← attrs a)
    | .elem n r md i a => do return .elem n r (← emode md) (← i.mapM (mapInstrM g)) (← attrs a)
    | .import_ md d => do return .import_ md (← mapDeclM g d)
    | .importGroup md ds => do return .importGroup md (← ds.mapM (mapDeclM g))
    | .conditional c th el => do
      let c' ← g c
      return .conditional c' ⟨← mapModuleM th.desc, th.loc⟩ (← el.mapM fun e => do return ⟨← mapModuleM e.desc, e.loc⟩)
    | f => pure f

end

/-- Every condition of a module, in source order (`mapModuleM`). -/
def collect (m : Module Loc) : List Cond :=
  ((mapModuleM (M := StateM (List Cond)) (fun c => do modify (c :: ·); pure c) m).run []).2.reverse

/-- Rewrite every condition of a module (`mapModuleM`). -/
def mapModule (g : Cond → Cond) (m : Module Loc) : Module Loc :=
  Id.run (mapModuleM (M := Id) (fun c => pure (g c)) m)

/-- The constant form of a condition's value: `.and []` is true, `.or []` false. -/
def constCond (b : Bool) : Cond := if b then .and [] else .or []

/-- `m` with every open condition replaced by its value in configuration `ρ`. -/
def apply (vs : Vars) (ρ : Config) (m : Module Loc) : Module Loc :=
  mapModule (fun c => constCond (eval vs ρ c)) m

/-- The direct sub-instructions of an instruction: operands and bodies, in source order
(the positions `InstrDesc.mapInfo` maps). -/
def instrChildren : InstrDesc Loc → List (Instr Loc)
  | .block _ _ x2 => x2.desc
  | .loop _ _ x2 => x2.desc
  | .while_ _ x1 x2 x3 => [x1] ++ x2.toList ++ x3.desc
  | .if_ _ _ x2 x3 x4 => [x2] ++ x3.desc ++ (((x4).map (·.desc)).getD [])
  | .tryTable _ _ _ x3 => x3.desc
  | .try_ _ _ x2 x3 x4 => x2.desc ++ x3.flatMap (·.2.desc) ++ (((x4).map (·.desc)).getD [])
  | .tryCatch _ _ x2 x3 => x2.desc ++ x3.flatMap (fun | .mk _ _ _ b => b.desc)
  | .unreachable => []
  | .nop => []
  | .hole => []
  | .null => []
  | .get _ => []
  | .path _ _ => []
  | .set _ _ x2 => [x2]
  | .tee _ x1 => [x1]
  | .call x0 x1 => [x0] ++ x1
  | .tailCall x0 x1 => [x0] ++ x1
  | .labelled _ x1 => [x1]
  | .char _ => []
  | .string _ _ => []
  | .int _ => []
  | .float _ => []
  | .cast x0 _ => [x0]
  | .castDesc x0 _ x2 => [x0] ++ [x2]
  | .test x0 _ => [x0]
  | .nonNull x0 => [x0]
  | .struct _ x1 => x1.filterMap (·.2)
  | .structDefault _ => []
  | .structDesc x0 x1 => [x0] ++ x1.filterMap (·.2)
  | .structDefaultDesc x0 => [x0]
  | .structGet x0 _ => [x0]
  | .getDescriptor x0 => [x0]
  | .structSet x0 _ x2 => [x0] ++ [x2]
  | .array _ x1 x2 => [x1] ++ [x2]
  | .arrayDefault _ x1 => [x1]
  | .arrayFixed _ x1 => x1
  | .arraySegment _ _ x2 x3 => [x2] ++ [x3]
  | .arrayGet x0 x1 => [x0] ++ [x1]
  | .arraySet x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .binOp _ x1 x2 => [x1] ++ [x2]
  | .unOp _ x1 => [x1]
  | .let_ _ x1 => x1.toList
  | .br _ x1 => x1.toList
  | .brIf _ x1 => [x1]
  | .brTable _ x1 => [x1]
  | .dispatch x0 _ _ x3 => [x0] ++ x3.flatMap (·.2.desc)
  | .match_ x0 x1 x2 => [x0] ++ x1.flatMap (·.2.desc) ++ x2.desc
  | .brOnNull _ x1 => [x1]
  | .brOnNonNull _ x1 => [x1]
  | .brOnCast _ _ x2 => [x2]
  | .brOnCastFail _ _ x2 => [x2]
  | .brOnCastDescEq _ _ x2 x3 => [x2] ++ [x3]
  | .brOnCastDescEqFail _ _ x2 x3 => [x2] ++ [x3]
  | .throw _ x1 => x1
  | .throwRef x0 => [x0]
  | .contNew _ x1 => [x1]
  | .contBind _ _ x2 => x2
  | .suspend _ x1 => x1
  | .resume _ _ x2 => x2
  | .resumeThrow _ _ _ x3 => x3
  | .resumeThrowRef _ _ x2 => x2
  | .switch _ _ x2 => x2
  | .on x0 _ => [x0]
  | .return_ x0 => x0.toList
  | .sequence x0 => x0
  | .select x0 x1 x2 => [x0] ++ [x1] ++ [x2]
  | .ifAnnotation _ x1 x2 => x1.desc ++ (((x2).map (·.desc)).getD [])

/-! ## The owner plan

Upstream's `Cond_plan` (`src/lib-wasm/cond_plan.ml`), over a module's field-level
conditionals, each identified by its field's source span. A **run** walks the
conditionals in stream order, deciding each one it reaches. A branch is **owned** by the
first run that selects it, and each conditional sits directly in a branch owned by some
run (`nodeOwner`, run 0 for a top-level one).

- **Phase A**, the worlds that exist. Run 0, the primary run, starts from `true`. At
  each conditional a run takes the then-branch when its assumption and the condition are
  satisfiable. It queues a run seeded with the other side when that side is a branch (or
  the then-side), no run owns it or has it queued, and the seed is satisfiable. Seeds
  are deduplicated by the configurations they hold.
- **Phase B**, the branches no world reaches, outermost first. A forced run replays the
  decisions of the run owning the enclosing branch, selects the dead branch, and takes
  `else` at every other conditional the owner did not decide.

Satisfiability is decided over `configurations`, which keep one region combination per
distinct outcome vector of the module's conditions. That is exact for the conjunctions
of those conditions that runs build. Upstream deduplicates seeds by BDD identity;
seeds are deduplicated here by the configurations they hold. The two agree when the
BDDs are canonical, which holds for boolean variables. So `Pipeline` uses the plan only
when every variable is boolean, and only for modules without statement-level
conditionals (upstream's `Body` items), which this plan does not model. Upstream's
4096-run limit applies to Phase A only: past it Phase A stops (`truncated`), and Phase
B's forced runs are not counted. The plan does the same. -/

/-- A field-level conditional and the conditionals directly in its branches. -/
inductive Item where
  | cond (key : Loc) (c : Cond) (then_ : List Item) (else_ : Option (List Item))
  /-- A body holding statement-level conditionals (upstream's `Body`): rank 0 for an
  initializer, 1 for a function body. -/
  | body (rank : Nat) (items : List Item)
  deriving Inhabited

/-- The statement-level conditionals in an instruction, in source order
(`instrChildren`), each keyed by its `#[if]` instruction's span. -/
partial def instrItems (i : Instr Loc) : List Item :=
  match i with
  | .mk (.ifAnnotation c th el) loc _ =>
    [.cond loc c (th.desc.flatMap instrItems) (el.map (·.desc.flatMap instrItems))]
  | .mk d _ _ => (instrChildren d).flatMap instrItems

/-- The shape of a module's conditionals, in order (`Typing.plan_shape`): field-level
conditionals with their nested ones, and the bodies holding statement-level ones, a
global's initializer at rank 0 and a function body at rank 1. Other initializers
(tables, segments) are not included; `Pipeline` uses the plan only where they hold no
conditional. -/
partial def items (m : Module Loc) : List Item :=
  m.flatMap fun f => match f.desc with
    | .conditional c th el => [.cond f.loc c (items th.desc) (el.map (items ·.desc))]
    | .func _ _ _ (_, body) _ =>
      match body.flatMap instrItems with | [] => [] | is => [.body 1 is]
    | .global _ _ _ init _ =>
      match instrItems init with | [] => [] | is => [.body 0 is]
    | _ => []

/-- The conditionals directly in a list of items, through the bodies it holds. -/
partial def direct (is : List Item) : List Loc :=
  is.flatMap fun | .cond k .. => [k] | .body _ b => direct b

/-- Every branch, outermost first (`branches`). -/
partial def branches (is : List Item) : List (Loc × Bool) :=
  is.flatMap fun
    | .cond k _ th el => ((k, true) :: branches th) ++ ((el.map fun e => (k, false) :: branches e).getD [])
    | .body _ b => branches b

/-- A run's assumption: the decisions it made, as literals. -/
abbrev Literals := List (Cond × Bool)

structure PlanState where
  decisions : List ((Nat × Loc) × Bool) := []
  owners : List ((Loc × Bool) × Nat) := []
  nodeOwner : List (Loc × Nat) := []
  queue : List Literals := []
  pending : List (Loc × Bool) := []
  deriving Inhabited

/-- The plan: every run's decisions, the owner of each branch, and whether Phase A
reached upstream's 4096-run limit (Phase B's forced runs are not counted). -/
structure Plan where
  runs : Nat
  decisions : List ((Nat × Loc) × Bool)
  owners : List ((Loc × Bool) × Nat)
  truncated : Bool
  deriving Inhabited

/-- Whether some configuration satisfies every literal. -/
def satisfiable (vs : Vars) (configs : List Config) (lits : Literals) : Bool :=
  configs.any fun ρ => lits.all fun (c, b) => eval vs ρ c == b

abbrev PlanM := StateM PlanState

def claim (r : Nat) (k : Loc) (side : Bool) (inside : List Item) : PlanM Unit :=
  modify fun st =>
    if st.owners.any (·.1 == (k, side)) then st
    else { st with owners := st.owners ++ [((k, side), r)]
                   nodeOwner := (direct inside).map (·, r) ++ st.nodeOwner }

/-- The conditionals of `is` a run reaches, in stream order: each decided by
`decide k asm c hasElse`, its selected branch entered; the bodies met are collected,
not entered (`conds`). -/
partial def conds (r : Nat) (decide : Loc → Literals → Cond → Bool → PlanM Bool)
    (asm : Literals) (bodies : List (Nat × List Item)) (is : List Item) :
    PlanM (Literals × List (Nat × List Item)) := do
  let mut asm := asm
  let mut bodies := bodies
  for it in is do
    match it with
    | .cond k c th el =>
      let d ← decide k asm c el.isSome
      modify fun st => { st with decisions := ((r, k), d) :: st.decisions }
      asm := asm ++ [(c, d)]
      let inside := if d then some th else el
      if let some ins := inside then
        claim r k d ins
        (asm, bodies) ← conds r decide asm bodies ins
    | .body rank b => bodies := bodies ++ [(rank, b)]
  return (asm, bodies)

/-- One run (`walk`): the conditionals it reaches, then the bodies it collected, by
rank (stable), with the same assumption. -/
partial def walk (r : Nat) (decide : Loc → Literals → Cond → Bool → PlanM Bool)
    (asm : Literals) (is : List Item) : PlanM Literals := do
  let (asm, bodies) ← conds r decide asm [] is
  let sorted := (bodies.filter (·.1 == 0)) ++ (bodies.filter (·.1 != 0))
  let mut asm := asm
  for (_, b) in sorted do
    asm := (← conds r decide asm [] b).1
  return asm

/-- `Cond_plan.make` (a covering plan) over `is`. -/
def plan (vs : Vars) (configs : List Config) (is : List Item) (maxRuns : Nat := 4096) : Plan := Id.run do
  let sat := satisfiable vs configs
  let key (lits : Literals) : List Bool := configs.map fun ρ => lits.all fun (c, b) => eval vs ρ c == b
  let mut st : PlanState := { nodeOwner := (direct is).map (·, 0), queue := [[]] }
  let mut seen : List (List Bool) := []
  let mut runs := 0
  let mut truncated := false
  -- Phase A. Every queued seed is a distinct (branch, side), so the queue is finite.
  for _ in [0:2 * (branches is).length + 2] do
    match st.queue with
    | [] => break
    | seed :: rest =>
      st := { st with queue := rest }
      if seen.contains (key seed) then continue
      if runs ≥ maxRuns then truncated := true; break
      seen := key seed :: seen
      let r := runs
      runs := runs + 1
      let decide (k : Loc) (asm : Literals) (c : Cond) (hasElse : Bool) : PlanM Bool := do
        let d := sat (asm ++ [(c, true)])
        let other := !d
        let s ← get
        if (other || hasElse) && !(s.owners.any (·.1 == (k, other))) && !(s.pending.contains (k, other)) then
          let seed' := asm ++ [(c, other)]
          if sat seed' then
            set { s with pending := (k, other) :: s.pending, queue := s.queue ++ [seed'] }
        return d
      st := ((walk r decide seed is).run st).2
  -- Phase B, outermost first, until every branch with a known parent is owned.
  let all := branches is
  for _ in [0:all.length + 1] do
    let mut progress := false
    for (k, side) in all do
      if st.owners.any (·.1 == (k, side)) then continue
      match st.nodeOwner.lookup k with
      | none => pure ()
      | some parent =>
        progress := true
        let r := runs
        runs := runs + 1
        let dec := st.decisions
        let decide (k' : Loc) (_ : Literals) (_ : Cond) (_ : Bool) : PlanM Bool :=
          pure (if k' == k then side else (dec.lookup (parent, k')).getD false)
        st := ((walk r decide [] is).run st).2
    if !progress then break
  return { runs, decisions := st.decisions, owners := st.owners, truncated }

/-- A run's selection: its decision at each conditional it reached. -/
def Plan.selection (p : Plan) (r : Nat) (k : Loc) : Option Bool := p.decisions.lookup (r, k)

/-- The run owning a branch. -/
def Plan.owner (p : Plan) (k : Loc) (side : Bool) : Option Nat := p.owners.lookup (k, side)

end Silmaril.Wasm.Wax.Full.Conditions
