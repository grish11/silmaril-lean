module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Render.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Aliases.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.DeclareRefs.Defs

@[expose] public section

/-! # Wax full lowering: WAT rendering of a text module

`modulefield` and `prepare` of `src/lib-wasm/output.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). This prints the published text module
(`Target.Text.Module`).

There are two output modes:
* `Mode.wax` prints what upstream prints, Wax extensions included: `(@type $a)` uses and
  definitions, `(@feature …)`, `(@string …)` and `(@if …)`.
* `Mode.plain` prints the module without Wax-only syntax, as `wax --desugar` does:
  - aliases are expanded (`Aliases.expand`);
  - functions referenced only from bodies are declared (`Resolve.declareRefs`), which
    strict reference validation requires;
  - `(@feature …)` is dropped; it changes only the `target_features` custom section;
  - `(@string …)` and `(@if …)` are errors.

  This is not, in general, WebAssembly 3.0 Core WAT. It uses the text syntax of every
  post-3.0 proposal the module uses, and of compact imports. It keeps the
  `(@metadata.code.…)` annotations, which a Core 3.0 reader treats as whitespace and a
  hint-aware reader turns into custom sections. `Wat.Plain.plainProfile` computes those
  requirements for each module.

Both modes print type uses as written: an explicit `(type $t)` stays, and an inline
signature stays inline. Hints stay on their instructions.

The layout follows upstream's structure:
* one field per line;
* a function, global or table initializer opens on its own line, with one instruction
  per line, indented, and the closing parenthesis on its own line;
* an unnamed module has no `(module …)` wrapper.

Upstream may break a long field over several lines and pack short ones; this layout does
not. The tests compare fields token by token with upstream (see `golden.py`) and
instruction lines exactly.

Offsets are written folded when they are a single instruction (`(i32.const 0)`), as
upstream prints them after `--unfold`, and as `(offset …)` otherwise. Element items are
written `(item …)` with flat instructions, or as a plain index list when the segment is
`func` (non-null function references) and every item is a `ref.func`. Type definitions
and recursion groups wider than upstream's margin are broken as upstream breaks them.
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Target Target.Text Silmaril.Wasm.Wax.Full.Escape

inductive Mode where
  | wax | plain
  deriving Repr, DecidableEq, Inhabited

def exportToks (ex : List String) : List String :=
  ex.map fun e => paren ["export", quote e]

/-- `fundecl`: a type use, with an empty inline signature omitted. -/
def funDecl (t : TTypeUse) : List String :=
  (t.1.map fun i => [paren ["type", idx i]]).getD [] ++
  (t.2.map fun f => if f.params.isEmpty && f.results.isEmpty then [] else funcType f).getD []

def tableType (t : Target.Text.TableType) : List String := limits t.limits ++ [refType t.reftype]

def kindName : ExternKind → String
  | .func => "func" | .table => "table" | .memory => "memory" | .global => "global"
  | .tag => "tag"

/-- The kind keyword and description of an import. -/
def importParts : Target.Text.ImportDesc → String × List String
  | .func exact tu => ("func", if exact then [paren ("exact" :: funDecl tu)] else funDecl tu)
  | .global g => ("global", [globalType g])
  | .tag tu => ("tag", funDecl tu)
  | .memory l => ("memory", limits l)
  | .table t => ("table", tableType t)

def importDescTok (id : Option String) (d : Target.Text.ImportDesc) : String :=
  let (k, ts) := importParts d
  paren (k :: optId id ++ ts)

/-- The instruction tokens of an inline expression (`(item …)`, `(offset …)`). -/
def inline (e : List TInstr) : Except String (List String) := do
  let ls ← instrsLines 0 e
  pure (ls.map (·.text))

/-- `expr name e`: a single instruction folded, several under `(name …)`. -/
def exprTok (name : String) (e : List TInstr) : Except String String := do
  match e with
  | [i] =>
    match i with
    | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .hinted .. =>
      pure (paren (name :: (← inline e)))
    | _ => pure (paren [← plain i])
  | _ => pure (paren (name :: (← inline e)))

/-- `function_indices`: the targets, when every item is one `ref.func`. -/
def functionIndices (es : List (List TInstr)) : Option (List TIdx) :=
  es.mapM fun | [.refFunc f] => some f | _ => none

def dataElem : DataValElem → String
  | .str b => quoteBytes b
  | .numList t vs => paren (storageType t :: vs)
  | .v128List vs => paren ("v128" :: vs.flatMap fun v => shape v.shape :: v.lanes)

def cmpOp : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="

def cond : Cond → String
  | .var v => idSpelling v
  | .string bs => quoteBytes ⟨bs.toArray⟩
  | .version a b c => paren [toString a, toString b, toString c]
  | .and cs => paren ("and" :: cs.map cond)
  | .or cs => paren ("or" :: cs.map cond)
  | .not c => paren ["not", cond c]
  | .cmp op a b => paren [cmpOp op, cond a, cond b]

/-- A field opened on its own line, with indented instruction lines and the closing
parenthesis alone. -/
def opened (d : Nat) (head : List String) (pre : List String) (body : List TInstr) :
    Except String (List Line) := do
  pure ([⟨d, "(" ++ " ".intercalate head⟩] ++ pre.map (⟨d + 1, ·⟩) ++
    (← instrsLines (d + 1) body) ++ [⟨d, ")"⟩])

def addrType (a : AddressType) : List String := match a with | .i32 => [] | .i64 => ["i64"]

/-- A type definition at depth `d`: on one line if it fits within the margin, else its
head and its body on two lines (upstream's `(type $x` break). -/
def subTypeLines (d : Nat) (name : Option String) (s : Target.SubType TIdx String) : List Line :=
  let one := subType name s
  if 2 * d + one.length ≤ margin then [⟨d, one⟩]
  else
    let head := "(type" ++ String.join (optId name |>.map (" " ++ ·))
    let body := ((one.drop head.length).toString.drop 1).toString
    [⟨d, head⟩, ⟨d + 1, body⟩]

/-- A recursion group: on one line if it fits, else `(rec`, one member per line, and
the closing parenthesis alone, as upstream lays it out. -/
def recLines (d : Nat) (r : Target.RecType TIdx String) : List Line :=
  let one := recType r
  match r.toList with
  | [(n, s)] => subTypeLines d n s
  | l =>
    if 2 * d + one.length ≤ margin then [⟨d, one⟩]
    else [⟨d, "(rec"⟩] ++ l.flatMap (fun (n, s) => subTypeLines (d + 1) n s) ++ [⟨d, ")"⟩]

/-- Lines joined on one line, as upstream lays out fields inside a `(@if …)` clause
(compact layout): items separated by a space, none before a closing parenthesis. -/
def inlineText (ls : List Line) : String :=
  ls.foldl (fun acc l =>
    if acc.isEmpty then l.text
    else if l.text.startsWith ")" then acc ++ l.text
    else acc ++ " " ++ l.text) ""

/-- A `(@then …)` or `(@else …)` clause on one line. -/
def clause (head : String) (fields : List Line) : Except String String :=
  pure ("(" ++ head ++ String.join ((groupFields fields).map (" " ++ ·)) ++ ")")
where
  /-- Split depth-0 lines into fields (a field starts at depth 0). -/
  groupFields (ls : List Line) : List String :=
    let groups := ls.foldl (fun (acc : List (List Line)) l =>
      if l.depth = 0 && !l.text.startsWith ")" then acc ++ [[l]]
      else match acc.getLast? with
        | some g => acc.dropLast ++ [g ++ [l]]
        | none => [[l]]) []
    groups.map inlineText

/-- A field `(head… item…)` on one line if it fits within the margin; otherwise, as
upstream's broken list, the head on its own line, one item per line one level in, and the
closing parenthesis alone. -/
def listLines (d : Nat) (head items : List String) : List Line :=
  let one := paren (head ++ items)
  if 2 * d + one.length ≤ margin then [⟨d, one⟩]
  else [⟨d, "(" ++ " ".intercalate head⟩] ++ items.map (⟨d + 1, ·⟩) ++ [⟨d, ")"⟩]

/-- The lines of one module field at depth `d`. -/
def fieldLines (mode : Mode) (d : Nat) : ModuleField → Except String (List Line)
  | .types r => pure (recLines d r)
  | .import_ m n id desc [] =>
    pure [⟨d, paren ["import", quote m, quote n, importDescTok id desc]⟩]
  | .import_ m n id desc ex =>
    let (k, ts) := importParts desc
    pure [⟨d, paren (k :: optId id ++ exportToks ex ++ [paren ["import", quote m, quote n]] ++ ts)⟩]
  | .importGroup1 m items =>
    pure (listLines d ["import", quote m] (items.map fun (n, id, desc) =>
      paren ["item", quote n, importDescTok id desc]))
  | .importGroup2 m desc items =>
    pure (listLines d ["import", quote m] (items.map (fun n => paren ["item", quote n]) ++
      [importDescTok none desc]))
  | .func id tu locals body ex prio => do
    let head := "func" :: optId id ++ exportToks ex ++ funDecl tu
    let pre := (prio.map fun p => [priorityHint p]).getD [] ++
      (if locals.isEmpty then [] else
        [" ".intercalate (locals.map fun (n, t) => paren ("local" :: optId n ++ [valType t]))])
    if body.isEmpty && pre.isEmpty then pure [⟨d, paren head⟩]
    else opened d head pre body
  | .memory id l none ex => pure [⟨d, paren ("memory" :: optId id ++ exportToks ex ++ limits l)⟩]
  | .memory id l (some init) ex =>
    pure [⟨d, paren ("memory" :: optId id ++ exportToks ex ++ addrType l.addressType ++
      [paren ("data" :: init.map dataElem)])⟩]
  | .table id t .default ex =>
    pure [⟨d, paren ("table" :: optId id ++ exportToks ex ++ tableType t)⟩]
  | .table id t (.expr e) ex => opened d ("table" :: optId id ++ exportToks ex ++ tableType t) [] e
  | .table id t (.segment es) ex => do
    let items ← match functionIndices es with
      | some fs => pure (fs.map idx)
      | none => es.mapM fun e => do pure (paren ("item" :: (← inline e)))
    pure [⟨d, paren ("table" :: optId id ++ exportToks ex ++ addrType t.limits.addressType ++
      [refType t.reftype, paren ("elem" :: items)])⟩]
  | .tag id tu ex => pure [⟨d, paren ("tag" :: optId id ++ exportToks ex ++ funDecl tu)⟩]
  | .global id g init ex => opened d ("global" :: optId id ++ exportToks ex ++ [globalType g]) [] init
  | .export n k i => pure [⟨d, paren ["export", quote n, paren [kindName k, idx i]]⟩]
  | .start f => pure [⟨d, paren ["start", idx f]⟩]
  | .elem id t init m => do
    let lst := if t.nullable = false && t.typ = .func then functionIndices init else none
    let modeToks ← match m with
      | .passive => pure []
      | .declare => pure ["declare"]
      | .active i off => do
        pure ((if i = .num 0 then [] else [paren ["table", idx i]]) ++ [← exprTok "offset" off])
    let items ← match lst with
      | some fs => pure (fs.map idx)
      | none => init.mapM fun e => do pure (paren ("item" :: (← inline e)))
    pure [⟨d, paren ("elem" :: optId id ++ modeToks ++
      [if lst.isSome then "func" else refType t] ++ items)⟩]
  | .data id init m => do
    let modeToks ← match m with
      | .passive => pure []
      | .active i off => do
        pure ((if i = .num 0 then [] else [paren ["memory", idx i]]) ++ [← exprTok "offset" off])
    pure [⟨d, paren ("data" :: optId id ++ modeToks ++ init.map dataElem)⟩]
  | .stringGlobal id ty init =>
    if mode = .plain then throw "(@string …) has no plain WAT form; desugar it first"
    else pure [⟨d, paren ("@string" :: idSpelling id :: (ty.map fun i => [idx i]).getD [] ++
      init.map quote)⟩]
  | .featureAnnotation n => pure (if mode = .plain then [] else [⟨d, featureAnnotation n⟩])
  | .typeAlias a t => pure (if mode = .plain then [] else [⟨d, typeAliasDef a t⟩])
  | .moduleIf c th el =>
    if mode = .plain then throw "(@if …) has no plain WAT form; specialize it first"
    else do
      let thenLine ← clause "@then" (← fieldsLines mode 0 th)
      let elseLines ← match el with
        | none => pure []
        | some fs => do pure [⟨d + 1, ← clause "@else" (← fieldsLines mode 0 fs)⟩]
      pure ([⟨d, "(@if " ++ cond c⟩, ⟨d + 1, thenLine⟩] ++ elseLines ++ [⟨d, ")"⟩])
where
  fieldsLines (mode : Mode) (d : Nat) : List ModuleField → Except String (List Line)
    | [] => pure []
    | f :: fs => do pure ((← fieldLines mode d f) ++ (← fieldsLines mode d fs))

/-- `prepare`: a module in the given mode, each line ended by a newline. -/
def renderModule (mode : Mode) (m : Target.Text.Module) : Except String String := do
  let m ← if mode = .plain then Aliases.expand (Resolve.declareRefs m) else pure m
  let ls ← match m.name with
    | none => (m.fields.mapM (fieldLines mode 0)).map List.flatten
    | some n => do
      let inner ← m.fields.mapM (fieldLines mode 1)
      pure ([⟨0, "(module " ++ idSpelling n⟩] ++ inner.flatten ++ [⟨0, ")"⟩])
  pure (String.join (ls.map fun l => l.render ++ "\n"))

end Silmaril.Wasm.Wax.Full.Wat
