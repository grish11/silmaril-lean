module

import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs

namespace Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation.Tests

-- An anonymous function takes a slot. A global sharing the exported
-- function's name is irrelevant to the function lookup.
example (env : Resolve.Env) (n : String) (suffix : List (Option String))
    (hf : env.funcs.toList = none :: some n :: suffix) (hu : some n ∉ suffix)
    (ty : Target.TTypeUse) (names : List String) :
    Bound env [(.func, 1), (.global, 5)] [⟨"external", n, .func false ty, names⟩] := by
  refine ⟨fun _ => ?_, trivial⟩
  exact resolve_slot env.funcs "export target" n [none] suffix hf (by simp) hu

meta section

private def fn : Located ImportDecl :=
  .noLoc ⟨.noLoc "f", .func none (some ⟨[], []⟩) false, [⟨"export", none, none, Loc.dummy⟩]⟩
private def g : Located ImportDecl := .noLoc ⟨.noLoc "g", .global false .i32, []⟩

private def lowered (enabled : Bool) (ds : List (Located ImportDecl)) : Option Target.Text.Module :=
  (Lower.lowerModule [.noLoc (.importGroup (.noLoc "env".toUTF8.toList) ds)]
    { compactImports := enabled }).toOption

#guard (lowered true [fn]).any fun m => m.fields matches [.import_ "env" "f" _ _ ["f"]]
#guard (lowered false [fn, g]).any fun m => m.fields matches
  [.import_ "env" "f" (some "f") (.func ..) ["f"], .import_ "env" "g" (some "g") (.global ..) []]
#guard (lowered true [fn, g]).any fun m => m.fields matches
  [.importGroup1 "env" [("f", some "f", .func ..), ("g", some "g", .global ..)],
   .export "f" .func (.id "f")]

private def rows : List Item :=
  [⟨"first", "hidden", .func false (none, none), []⟩,
   ⟨"read", "x", .global ⟨false, .i32⟩, ["read"]⟩,
   ⟨"run", "x", .func false (none, none), ["run", "again"]⟩]

private def bodies : List Target.Text.ModuleField :=
  [.func (some "value") (none, some ⟨#[], #[.i32]⟩) [] [.globalGet (.id "x")] [] none,
   .func none (none, none) []
     [.call (.id "x"), .call (.num 2), .drop, .refFunc (.id "x"), .drop,
      .refFunc (.num 1), .drop, .refFunc (.id "hidden"), .drop, .refFunc (.num 1), .drop] [] none]

private def checkBlock (enabled existing : Bool) : Bool := Id.run do
  let pre := if enabled then compact "env" rows else ordinary "env" rows
  let es := if existing then [Target.Text.ModuleField.elem (some "seg") ⟨false, .func⟩ [] .declare]
    else []
  let m : Target.Text.Module := { fields := pre ++ es ++ bodies }
  let .ok u := SugarExpand.expandChecked m | return false
  let fields := (Resolve.prepared {} u).fields
  let [seg] := fields.filter (· matches .elem ..) | return false
  -- Numeric slot 1 and symbolic x resolve to the same function. Only x
  -- was declared by exports. Missing raw keys keep their first-use order.
  let .elem id _ [[.refFunc (.num 1)], [.refFunc (.id "hidden")]] .declare := seg | return false
  let .ok o := Resolve.module_ { compactImports := enabled } m | return false
  let [scalar, void] := o.payload.code | return false
  let [.globalGet 0] := scalar.body | return false
  let .call 1 :: .call 2 :: _ := void.body | return false
  return id == (if existing then some "seg" else none) &&
    o.payload.exports == [⟨"read", .global, 0⟩, ⟨"run", .func, 1⟩, ⟨"again", .func, 1⟩]

#guard checkBlock false false
#guard checkBlock true false
#guard checkBlock false true
#guard checkBlock true true

end
end Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation.Tests
