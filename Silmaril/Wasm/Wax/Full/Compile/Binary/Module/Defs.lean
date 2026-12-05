module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs

@[expose] public section

/-! # Binary module writer

`Wasm_output.module_` of `src/lib-wasm/wasm_output.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/wasm_output.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), without source maps. Sections are
written in upstream's order:

type (1), import (2), function (3), table (4), memory (5), tag (13), global (6),
export (7), start (8), element (9), data count (12, whenever there is data),
the `metadata.code.{branch_hint,instr_freq,call_targets,compilation_priority}`
custom sections, code (10), data (11), `target_features`, `name`.

Upstream writes several indices (function types, export and start indices, tag and
import type indices) with its signed writer `sint`. For an index in `[64, 128)` this is
a two-byte, non-minimal but valid `u32` (`Leb.Thms` proves that the unsigned reading of
`sleb n` is `n`); the writer does the same to keep byte equality with the reference.

The import section keeps the entries' grouping and, like upstream's
`shared_type_groups`, writes a `group1` whose items share one description with the
`group2` encoding. Hints are collected per function body, with offsets from the start
of the body (its locals vector included), and emitted in increasing order.
-/

namespace Silmaril.Wasm.Wax.Full.Binary

open Target

/-- An index written with the signed writer (upstream `Encoder.sint` on an index). -/
def sIdx (n : Nat) (what : String) : Enc Unit :=
  if n < 2 ^ 32 then bytes (sleb n) else fail s!"{what} {n} does not fit in u32"

/-- The bytes of an encoder run from an empty buffer. -/
def sub (e : Enc Unit) : Enc Out := do
  match run e with
  | .ok o => pure o
  | .error err => fail err

/-- A section: its id, the `u32` length of its content, the content. -/
def sect (id : Nat) (content : Enc Unit) : Enc Unit := do
  let o ← sub content
  byte id
  u32 o.bytes.size "section size"
  bytes o.bytes.toList

/-- A custom section (id 0) with its name. -/
def customSection (nm : String) (content : Enc Unit) : Enc Unit :=
  sect 0 (do name nm; content)

def externKindByte : ExternKind → Nat
  | .func => 0 | .table => 1 | .memory => 2 | .global => 3 | .tag => 4

def importDesc : ImportDesc → Enc Unit
  | .func exact t => do byte (if exact then 0x20 else 0x00); sIdx t "type index"
  | .table t => do byte 0x01; tableType t
  | .memory l => do byte 0x02; limits l
  | .global g => do byte 0x03; globalType g
  | .tag t => do byte 0x04; byte 0x00; sIdx t "type index"

/-- `shared_type_groups`: a `group1` of at least two items with one shared description
is written as a `group2`. -/
def sharedTypeGroup : ImportEntry → ImportEntry
  | .group1 m items@((_, d₀) :: _ :: _) =>
      if items.all (·.2 == d₀) then .group2 m d₀ (items.map (·.1)) else .group1 m items
  | e => e

def importEntry : ImportEntry → Enc Unit
  | .single i => do name i.module; name i.name; importDesc i.desc
  | .group1 m items => do
      name m; name ""; byte 0x7F
      vec (fun (n, d) => do name n; importDesc d) items
  | .group2 m d names => do
      name m; name ""; byte 0x7E; importDesc d; vec name names

/-- The function indices of an element list made only of `ref.func`. -/
def funcIndices? : List (List BInstr) → Option (List Nat)
  | [] => some []
  | [.refFunc f] :: es => (funcIndices? es).map (f :: ·)
  | _ :: _ => none

/-- An element segment, choosing the flags as upstream does: the compact function
index list for `(ref func)` segments of `ref.func`s, flag `0x04` for an active
`funcref` segment of table 0, and explicit reference types otherwise. -/
def elemSegment (e : Elem) : Enc Unit := do
  let isRefFunc := !e.type.nullable && e.type.typ == .func
  let isFuncref := e.type.nullable && e.type.typ == .func
  let idxs := if isRefFunc then funcIndices? e.init else none
  let exprs := vec expr e.init
  match e.mode, idxs with
  | .active 0 off, some is => do byte 0x00; expr off; vec (u32 · "function index") is
  | .active 0 off, none =>
      if isFuncref then do byte 0x04; expr off; exprs
      else do byte 0x06; u32 0 "table index"; expr off; refType e.type; exprs
  | .active t off, some is => do
      byte 0x02; u32 t "table index"; expr off; byte 0x00; vec (u32 · "function index") is
  | .passive, some is => do byte 0x01; byte 0x00; vec (u32 · "function index") is
  | .declare, some is => do byte 0x03; byte 0x00; vec (u32 · "function index") is
  | .active t off, none => do byte 0x06; u32 t "table index"; expr off; refType e.type; exprs
  | .passive, none => do byte 0x05; refType e.type; exprs
  | .declare, none => do byte 0x07; refType e.type; exprs

def dataSegment (d : Data) : Enc Unit := do
  let payload := do u32 d.init.size "data size"; bytes d.init.toList
  match d.mode with
  | .passive => do byte 0x01; payload
  | .active 0 off => do byte 0x00; expr off; payload
  | .active mem off => do byte 0x02; u32 mem "memory index"; expr off; payload
  | .declare => fail "a data segment cannot be declarative"

/-- `coalesce_locals`: runs of equal local types. -/
def coalesceLocals : List BValType → List (Nat × BValType)
  | [] => []
  | t :: ts =>
    match coalesceLocals ts with
    | (n, t') :: rest => if t == t' then (n + 1, t) :: rest else (1, t) :: (n, t') :: rest
    | [] => [(1, t)]

/-- One function body: its byte string and its hints, by body offset. -/
def codeBody (c : Code) : Enc Out :=
  sub do
    vec (fun (n, t) => do u32 n "local count"; valType t) (coalesceLocals c.locals)
    expr c.body

/-- Per-function payloads of one `metadata.code.*` section. -/
abbrev HintEntries := List (Nat × List (Nat × List UInt8))

def hintPayloads (hs : List (Nat × Hints Nat)) (f : Hints Nat → Option (List UInt8)) :
    List (Nat × List UInt8) :=
  hs.filterMap fun (o, h) => (f h).map (o, ·)

def branchPayload (h : Hints Nat) : Option (List UInt8) :=
  h.branch.map fun b => [if b then 1 else 0]

def freqPayload (h : Hints Nat) : Option (List UInt8) :=
  h.freq.map fun f => [(f % 256).toUInt8]

def targetsPayload (h : Hints Nat) : Option (List UInt8) :=
  h.targets.map fun l => l.flatMap fun (f, p) => uleb f ++ uleb p

def priorityPayload (p : Priority) : List UInt8 :=
  uleb p.compilation ++ (p.optimization.map uleb).getD []

/-- `output_code_metadata_section`. -/
def codeMetadataSection (nm : String) (entries : HintEntries) : Enc Unit :=
  unless entries.isEmpty do
    customSection ("metadata.code." ++ nm) do
      vec (fun (f, hs) => do
        u32 f "function index"
        vec (fun (o, p) => do u32 o "offset"; u32 p.length "payload size"; bytes p) hs) entries

/-- A name map, sorted by index; an index bound twice is an error. -/
def sortedNames {α : Type} (l : List (Nat × α)) : Enc (List (Nat × α)) := do
  let s := l.mergeSort fun a b => a.1 ≤ b.1
  let rec dup : List (Nat × α) → Bool
    | a :: b :: r => a.1 == b.1 || dup (b :: r)
    | _ => false
  if dup s then fail "a name map binds an index twice" else pure s

def nameSubsection (id : Nat) (l : List (Nat × String)) : Enc Unit := do
  unless l.isEmpty do
    let s ← sortedNames l
    let o ← sub (vec (fun (i, n) => do u32 i; name n) s)
    byte id; u32 o.bytes.size "subsection size"; bytes o.bytes.toList

def indirectNameSubsection (id : Nat) (l : List (Nat × List (Nat × String))) : Enc Unit := do
  unless l.isEmpty do
    let s ← sortedNames l
    let o ← sub (vec (fun (i, inner) => do
      u32 i; vec (fun (j, n) => do u32 j; name n) (← sortedNames inner)) s)
    byte id; u32 o.bytes.size "subsection size"; bytes o.bytes.toList

/-- The `name` section; `labels := false` omits label names (upstream `~label_names`). -/
def nameSection (n : Names) (labels : Bool) : Enc Unit := do
  let o ← sub do
    if let some m := n.module then
      let s ← sub (name m)
      byte 0x00; u32 s.bytes.size "subsection size"; bytes s.bytes.toList
    nameSubsection 0x01 n.functions
    indirectNameSubsection 0x02 n.locals
    if labels then indirectNameSubsection 0x03 n.labels
    nameSubsection 0x04 n.types
    nameSubsection 0x05 n.tables
    nameSubsection 0x06 n.memories
    nameSubsection 0x07 n.globals
    nameSubsection 0x08 n.elem
    nameSubsection 0x09 n.data
    indirectNameSubsection 0x0A n.fields
    nameSubsection 0x0B n.tags
  unless o.bytes.isEmpty do customSection "name" (bytes o.bytes.toList)

/-- Writer options (upstream `~label_names`). -/
structure Options where
  labelNames : Bool := true

/-- `module_`: the whole binary. -/
def module (m : Module) (opts : Options := {}) : Enc Unit := do
  bytes [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  unless m.types.isEmpty do sect 1 (vec recType m.types)
  unless m.imports.isEmpty do sect 2 (vec (importEntry ∘ sharedTypeGroup) m.imports)
  unless m.functions.isEmpty do sect 3 (vec (sIdx · "type index") m.functions)
  unless m.tables.isEmpty do
    sect 4 (vec (fun t => match t.init with
      | some e => do byte 0x40; byte 0x00; tableType t.type; expr e
      | none => tableType t.type) m.tables)
  unless m.memories.isEmpty do sect 5 (vec limits m.memories)
  unless m.tags.isEmpty do sect 13 (vec (fun t => do byte 0x00; sIdx t "type index") m.tags)
  unless m.globals.isEmpty do
    sect 6 (vec (fun g => do globalType g.type; expr g.init) m.globals)
  unless m.exports.isEmpty do
    sect 7 (vec (fun e => do
      name e.name; byte (externKindByte e.kind); sIdx e.index "export index") m.exports)
  if let some s := m.start then sect 8 (sIdx s "function index")
  unless m.elem.isEmpty do sect 9 (vec elemSegment m.elem)
  unless m.data.isEmpty do sect 12 (u32 m.data.length "data count")
  unless m.code.isEmpty do
    let base := m.numFuncImports
    let bodies ← m.code.mapM codeBody
    let indexed := (m.code.zip bodies).zipIdx.map fun ((c, o), k) => (base + k, c, o)
    let entries (f : Hints Nat → Option (List UInt8)) : HintEntries :=
      indexed.filterMap fun (fi, _, o) =>
        match hintPayloads o.hints.toList f with
        | [] => none
        | l => some (fi, l)
    codeMetadataSection "branch_hint" (entries branchPayload)
    codeMetadataSection "instr_freq" (entries freqPayload)
    codeMetadataSection "call_targets" (entries targetsPayload)
    codeMetadataSection "compilation_priority"
      (indexed.filterMap fun (fi, c, _) => c.priority.map fun p => (fi, [(0, priorityPayload p)]))
    sect 10 (vec (fun (o : Out) => do u32 o.bytes.size "body size"; bytes o.bytes.toList) bodies)
  unless m.data.isEmpty do sect 11 (vec dataSegment m.data)
  unless m.targetFeatures.isEmpty do
    customSection "target_features" (vec (fun (p, n) => do bytes [p]; name n) m.targetFeatures)
  nameSection m.names opts.labelNames

/-- The binary of a module. -/
def moduleBytes (m : Module) (opts : Options := {}) : Except String ByteArray :=
  (run (module m opts)).map fun o => ⟨o.bytes⟩

end Silmaril.Wasm.Wax.Full.Binary
