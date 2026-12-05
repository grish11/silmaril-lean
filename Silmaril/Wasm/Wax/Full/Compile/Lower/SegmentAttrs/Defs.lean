module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs

@[expose] public section

/-! # Attributes on data and element segments

Upstream's typer accepts no annotation on a `data` or `elem` field. In `check_attributes`
(`src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) these fields get
`export_ok = start_ok = module_ok = import_ok = priority_ok = false`, so
`check_attribute_list` reports every attribute they carry. This module is the same rule:
`segmentAttrError?` gives the diagnostic `wax` v0.3.0 prints, or `none` for a segment
without attributes.

## Which diagnostic

Upstream reports one diagnostic per problem and prints the first by source position:
* Attributes are checked in source order, so the first attribute decides.
* Within one attribute, a known name with a malformed value reports the value first
  (`The export annotation expects a string.`), then `The X annotation is not allowed
  here.`; both are at the attribute's span, and the value error comes first.
* An unknown name is `Unknown annotation 'x'.`
* A guard on any name but `export`/`start` is also reported, but at its `if` keyword,
  which follows the attribute's start. On a segment every attribute already has an error
  at its start, so the guard's is never the one printed. The guard does not change the
  verdict.

Every case was checked against the `wax` v0.3.0 release binary, with and without `-D`
(`tests/wax-full/cases/memory-data/reject_segment_attr_*.wax`,
`tests/wax-full/cases/tables-elem/reject_segment_attr_*.wax`, and
`Lower.SegmentAttrsTests`).

## Scope

Only the attributes of `data` and `elem` fields. Segments declared inside a memory
(`MemData`) have no attributes in the syntax. Specialization (`-D`) is unchanged: it still
does not walk segments, as upstream's `Cond_specialize` does not, so a guard on a segment
attribute stays open. The pipeline then checks each configuration, and this check reports
upstream's message before the refusal to emit an open conditional.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.SegmentAttrs

/-- The attribute names upstream knows (`check_attribute_list`). Each is allowed somewhere
else, but not on a segment. -/
def knownNames : List String :=
  ["export", "start", "module", "feature", "import", "priority", "optimization", "run_once"]

/-- A string literal value (`{desc = String _}`), whatever its prefix. -/
def isString : Option (Instr Loc) → Bool
  | some (.mk (.string _ _) _ _) => true
  | _ => false

/-- An integer literal in the `u32` range (`int_literal` below `0x1_0000_0000`). -/
def isU32 : Option (Instr Loc) → Bool
  | some (.mk (.int n) _ _) => match intOfString? n with
    | some v => v < 2 ^ 32
    | none => false
  | _ => false

/-- The value-shape error of a known attribute (`annotation_value_mismatch`), if any. -/
def valueError? (name : String) (value : Option (Instr Loc)) : Option String :=
  let expects (what : String) := some s!"The {name} annotation expects {what}."
  match name with
  | "export" => if value.isNone || isString value then none else expects "a string"
  | "start" | "run_once" => if value.isNone then none else expects "no value"
  | "module" | "feature" | "import" => if isString value then none else expects "a string"
  | "priority" | "optimization" => if isU32 value then none else expects "an integer in the u32 range"
  | _ => none

/-- The first diagnostic of one attribute on a segment. Every attribute has one: a value
error, else `not allowed here`, else `Unknown annotation`. -/
def attrError (a : Attribute) : String :=
  if knownNames.contains a.name then
    (valueError? a.name a.value).getD s!"The {a.name} annotation is not allowed here."
  else s!"Unknown annotation '{a.name}'."

/-- The diagnostic `wax` v0.3.0 prints for the attributes of a `data` or `elem` field,
or `none` when it has none. -/
def segmentAttrError? (attrs : List Attribute) : Option String :=
  attrs.head?.map attrError

/-- `segmentAttrError?` as a check. -/
def check (attrs : List Attribute) : Except String Unit :=
  match segmentAttrError? attrs with
  | some msg => .error msg
  | none => .ok ()

end Silmaril.Wasm.Wax.Full.Lower.SegmentAttrs
