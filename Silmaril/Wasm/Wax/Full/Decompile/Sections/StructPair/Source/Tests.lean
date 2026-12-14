module

meta import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source

open Binary.Decode.NumericGroups

meta section

private def reads (pre post : List Signature) : Bool :=
  match Convert.decompileBytes (typesBytes pre post) with
  | .error _ => false
  | .ok m =>
    match Render.render m with
    | .error _ => false
    | .ok s =>
      match parseString s with
      | .error _ => false
      | .ok p => m == ast pre post && relocModule Loc.dummy p == m && Render.render p == .ok s

#guard reads [] []
#guard Render.render (ast [] []) ==
  .ok "rec {\n    type t_0 = { next: &?t_1 };\n    type t_1 = { next: &?t_0 };\n}\n"

-- Cross a decimal name boundary and exercise no, one and several numeric results.
#guard reads (List.replicate 9 ⟨[.int .i64], []⟩)
  [⟨[], [.float .f32]⟩, ⟨[.float .f64], [.int .i32, .float .f32]⟩]
#guard reads (List.replicate 63 ⟨[], []⟩) [⟨[.int .i32], []⟩]

private def binding (x : String) (s : SubType) : Located (Ident × SubType) :=
  Convert.L (Convert.ident x, s)

private def refMember (field target : String) (isMutable nullable : Bool) : SubType :=
  ⟨.struct [Convert.L (Convert.ident field,
    ⟨isMutable, .value (.ref ⟨nullable, .type_ (Convert.ident target)⟩)⟩)], none, true, none, none⟩

private def rejected (g : RecType) : Bool :=
  Render.field (.type_ g) == .error "render: recursion groups not supported yet"

-- Both references match. Reject noncanonical, unsafe, duplicate and nonconsecutive names.
private def badNames (x y : String) : Bool :=
  rejected [binding x (refMember "next" y false true), binding y (refMember "next" x false true)]

#guard badNames "t_00" "t_1"
#guard badNames "t_0" "t_1 }; type injected = fn(); //"
#guard badNames "t_0" "t_0"
#guard badNames "t_0" "t_2"

private def badLeft (s : SubType) : Bool :=
  rejected [binding "t_0" s, binding "t_1" (member 0)]

#guard badLeft (member 0)
#guard rejected [binding "t_0" (member 1), binding "t_1" (member 2)]
#guard badLeft (refMember "wrong" "t_1" false true)
#guard badLeft (refMember "next" "t_1" true true)
#guard badLeft (refMember "next" "t_1" false false)
#guard badLeft { member 1 with final := false }
#guard badLeft { member 1 with supertype := some (Convert.ident "t_0") }
#guard badLeft { member 1 with descriptor := some (Convert.ident "t_1") }
#guard badLeft { member 1 with describes := some (Convert.ident "t_1") }
#guard rejected (pair 0 ++ [binding "t_2" (member 0)])
#guard rejected (numeric ⟨[], []⟩ 0 ++ numeric ⟨[], []⟩ 1)

end
end Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
