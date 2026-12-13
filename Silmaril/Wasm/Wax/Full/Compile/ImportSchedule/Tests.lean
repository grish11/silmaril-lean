module

import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs

namespace Silmaril.Wasm.Wax.Full.ImportSchedule.Tests

open Target

-- An arbitrary cut, with unrelated fields and bodies on either side.
example (host : String) (left right : List (String × Option String × Text.ImportDesc))
    (before after : List Text.ModuleField) (exportName : String) (i : TIdx) :
    Resolve.spaces (before ++ [.importGroup1 host (left ++ right)] ++ after) =
      Resolve.spaces (before ++
        [.importGroup1 host left, .export exportName .func i, .importGroup1 host right] ++ after) := by
  apply spaces_eq
  apply layout_context
  simp [layout, declarations]

meta section

private def voidUse : TTypeUse := (some (.id "void"), none)
private def scalarUse : TTypeUse := (some (.id "scalar"), none)
private def ft (name : String) (results : Array TValType) : Text.ModuleField :=
  .types #[(some name, { typ := .func ⟨#[], results⟩, supertype := none, final := true })]

private def tableTy : Text.TableType := ⟨{ min := 1, max := none }, ⟨true, .func⟩⟩
private def items : List (String × Option String × Text.ImportDesc) :=
  [("f", some "shared", .func false voidUse),
   ("g", some "shared", .global ⟨false, .i32⟩), ("t", some "shared", .table tableTy)]

private def fields : List Text.ModuleField :=
  [ft "void" #[], ft "scalar" #[.i32],
   .importGroup2 "first" (.func false voidUse) ["anonymous"],
   .importGroup1 "env" items,
   .export "g" .global (.id "shared"), .export "f" .func (.id "shared"),
   .export "t" .table (.id "shared"), .export "again" .func (.id "shared"),
   .elem none ⟨true, .func⟩ [] .passive,
   .elem (some "later") ⟨true, .func⟩ [] .passive,
   .table (some "local") tableTy (.segment [[.refFunc (.id "value")]]) ["local"],
   .func (some "value") scalarUse [] [.const (.i32 "7")] [] none,
   .func (some "work") voidUse []
     [.call (.id "shared"), .call (.id "value"), .drop,
      .const (.i32 "0"), .callIndirect (.id "local") scalarUse, .drop, .elemDrop (.id "later")]
     [] none]

private def expected : List Target.Export :=
  [⟨"g", .global, 0⟩, ⟨"f", .func, 1⟩, ⟨"t", .table, 0⟩, ⟨"again", .func, 1⟩,
   ⟨"local", .table, 1⟩]

private def scan (fs : List Text.ModuleField) : Except String (List Target.Export) := do
  let env ← Resolve.spaces fs
  return (← fs.foldlM (advance env) ([], [])).1

#guard (scan fields).toOption == some expected
#guard (scan (layout fields)).toOption == some []
#guard (scan (fields ++ [.export "bad" .func (.id "missing")])).toOption.isNone
#guard (scan (fields ++ [.func (some "shared") voidUse [] [] [] none])).toOption.isNone

-- Check absolute operands, the defined table's inline segment and the Core
-- export list against independent expectations, under both encodings.
private def checkSlots (compact : Bool) : Bool := Id.run do
  let fs := if compact then fields else layout fields
  let .ok o := Resolve.module_ { compactImports := compact } { fields := fs } | return false
  let .ok (m, _) := Bridge.toCoreModule o.payload | return false
  let [_, work] := o.payload.code | return false
  let [.call 1, .call 2, .drop, .const _, .callIndirect 1 1, .drop, .elemDrop 1] :=
    work.body | return false
  let [_, _, seg] := o.payload.elem | return false
  let .active 1 _ := seg.mode | return false
  let [[.refFunc 2]] := seg.init | return false
  return o.payload.functions == [1, 0] &&
    (m.exports.map Bridge.toTargetExport == if compact then expected else [])

#guard checkSlots true
#guard checkSlots false

end
end Silmaril.Wasm.Wax.Full.ImportSchedule.Tests
