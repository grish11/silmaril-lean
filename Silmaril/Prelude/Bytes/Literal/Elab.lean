module

public import Silmaril.Prelude.Bytes.Literal.Defs
public meta import Silmaril.Prelude.Bytes.Literal.Defs
public meta import Silmaril.Prelude.SliceCert.Defs
public meta import Lean.Elab.Command

namespace Silmaril.KBytes.Literal

open Lean Elab Command Term

declare_syntax_cat kbytesWindow
syntax "(" num "," num ")" : kbytesWindow

/-- Emit a literal and just the requested block and byte-window equations. The chunk literals
are packed little-endian. The root identifier is relative to the enclosing namespace. -/
syntax "kbytes_literal " ident &" block_size " num &" size " num &" chunks " "[" num,* "]"
  &" blocks " "[" num,* "]" &" windows " "[" kbytesWindow,* "]" : command

/-- Obtain the registered proof of a block selection. -/
syntax "byte_cert% " ident &" block " num : term

/-- Obtain the registered proof of a byte window selection. -/
syntax "byte_cert% " ident &" window " num &" to " num : term

private meta inductive Selection where
  | block (index : Nat)
  | window (start stop : Nat)

private meta def Selection.key (root : Name) : Selection → SliceCert.Key
  | .block index => ⟨root, ``block?, #[mkNatLit index]⟩
  | .window start stop => ⟨root, ``window?, #[mkNatLit start, mkNatLit stop]⟩

private meta def Selection.suffix : Selection → String
  | .block index => s!"_{index}"
  | .window start stop => s!"_{start}_to_{stop}"

private meta def Selection.get (source : Literal) : Selection → Option KBytes
  | .block index => source.block? index
  | .window start stop => source.window? start stop

private meta def certTerm (root : Syntax) (selection : Selection) : TermElabM Expr := do
  let rootName ← realizeGlobalConstNoOverloadWithInfo root
  SliceCert.proof (selection.key rootName)

elab_rules : term
  | `(byte_cert% $root block $index) => certTerm root (.block index.getNat)
  | `(byte_cert% $root window $start to $stop) => certTerm root (.window start.getNat stop.getNat)

private meta def natTerm (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩

private meta def treeTerm : KBytes → CommandElabM (TSyntax `term)
  | .leaf n val => `(KBytes.leaf $(natTerm n) $(natTerm val))
  | .node n left right => do
    `(KBytes.node $(natTerm n) $(← treeTerm left) $(← treeTerm right))

private meta def Selection.lhs (root : Ident) : Selection → CommandElabM (TSyntax `term)
  | .block index => `(block? $root $(natTerm index))
  | .window start stop => `(window? $root $(natTerm start) $(natTerm stop))

private meta def emitSelection (root : Name) (selection : Selection) (name : Name)
    (value : KBytes) (leafBits : Nat) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let equation := name.appendAfter "_eq"
  let partId := mkIdent name
  let lhs ← selection.lhs (mkCIdent root)
  let threshold : TSyntax `num := ⟨Syntax.mkNumLit (toString (max 256 leafBits))⟩
  elabCommand (← `(@[expose] public def $partId : KBytes := $(← treeTerm value)))
  elabCommand (← `(set_option Elab.async false in
    set_option exponentiation.threshold $threshold:num in
    public theorem $(mkIdent equation) : $lhs = some $(mkCIdent (ns ++ name)) := by rfl))
  unless ← MonadLog.hasErrors do
    liftCoreM <| SliceCert.register (selection.key root) (ns ++ equation)

private meta def emit (id : Ident) (width size : Nat) (chunks : List Nat)
    (selections : Array Selection) : CommandElabM Unit := do
  let .str .anonymous base := id.getId
    | throwErrorAt id "kbytes_literal requires a simple identifier in the current namespace"
  unless width > 0 do throwErrorAt id "kbytes_literal: block size must be positive"
  unless chunks.length == (size + width - 1) / width do
    throwErrorAt id "kbytes_literal: wrong chunk count for {size} bytes with block size {width}"
  -- The landed constructor has 64 binary levels before its chain fallback.
  unless chunks.length ≤ 2 ^ 64 do throwErrorAt id "kbytes_literal: too many blocks for the balanced tree"
  for (val, i) in chunks.zipIdx do
    let logicalWidth := min width (size - i * width)
    unless val == 0 || val.log2 / 8 < logicalWidth do
      throwErrorAt id "kbytes_literal: chunk {i} exceeds its {logicalWidth} logical bytes"
  let tree := KBytes.ofChunks width size chunks
  let some source := ofKBytes? tree width
    | throwErrorAt id "kbytes_literal: malformed KBytes tree"
  unless tree.len == size do throwErrorAt id "kbytes_literal: incorrect tree length"
  let ns ← getCurrNamespace
  let root := ns ++ id.getId
  let mut names := #[id.getId]
  let mut parts := #[]
  for selection in selections do
    let name := Name.mkSimple (base ++ selection.suffix)
    let some value := selection.get source
      | throwErrorAt id "kbytes_literal: selection `{ns ++ name}` is outside the logical bounds"
    names := names.push name |>.push (name.appendAfter "_eq")
    parts := parts.push (selection, name, value)
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  for name in names do
    let qualified := ns ++ name
    if seen.contains qualified || env.contains qualified || env.contains (mkPrivateName env qualified) then
      throwErrorAt id "kbytes_literal: declaration name collision `{qualified}`"
    seen := seen.insert qualified
  try
    elabCommand (← `(public def $id : Literal :=
      ⟨$(← treeTerm tree), $(natTerm width), by decide, rfl⟩))
    for (selection, name, value) in parts do
      if ← MonadLog.hasErrors then break
      emitSelection root selection name value (8 * min width size)
    if ← MonadLog.hasErrors then setEnv env
  catch ex =>
    setEnv env
    throw ex

elab_rules : command
  | `(kbytes_literal $id block_size $width size $size chunks [$chunks,*]
        blocks [$blocks,*] windows [$windows,*]) => do
    let ranges ← windows.getElems.mapM fun stx => match stx with
      | `(kbytesWindow| ($start, $stop)) => pure (Selection.window start.getNat stop.getNat)
      | _ => throwUnsupportedSyntax
    let selections := blocks.getElems.map (fun n => Selection.block n.getNat) ++ ranges
    emit id width.getNat size.getNat (chunks.getElems.toList.map (·.getNat)) selections

end Silmaril.KBytes.Literal
