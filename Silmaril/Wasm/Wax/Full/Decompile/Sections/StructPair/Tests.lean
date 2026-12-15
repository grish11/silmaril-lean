module

meta import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair

open Binary.Decode.NumericGroups

meta section

private def resolves (d : Module Loc) (pre post : List Signature) : Bool :=
  let gs := d.filterMap fun f => match f.desc with | .type_ r => some r | _ => none
  match gs.mapM (Lower.recType id) with
  | .error _ => false
  | .ok rs =>
    let fields := rs.map Target.Text.ModuleField.types
    match Resolve.spaces fields with
    | .error _ => false
    | .ok env =>
      match Resolve.explicitTypes env fields with
      | .error _ => false
      | .ok (ts, _, _) =>
        ts == (typesModule pre post).types &&
          env.types.toList == (List.range (pre.length + 2 + post.length)).map (some ∘ Convert.typeName)

private def accepts (pre post : List Signature) : Bool :=
  if hs : payloadBound pre post < 2 ^ 32 then
    match Convert.decompile (coreModule pre post hs), Convert.decompileBytes (typesBytes pre post) with
    | .ok d, .ok d' => d == ast pre post && d' == d && resolves d pre post
    | _, _ => false
  else false

#guard accepts [] []
-- Slots 63 and 64 straddle the signed LEB128 boundary. The suffix starts at 65.
#guard accepts (List.replicate 63 ⟨[.int .i32], []⟩)
  [⟨[], [.float .f64]⟩, ⟨[.float .f32, .int .i64], [.int .i32, .float .f64]⟩]

private def zero := corePair 0 (by decide)

-- Each of these passes Core validation. Require the original conversion error.
private def rejected (m : Wasm.Module) : Bool :=
  match Convert.decompile m with
  | .error (.outOfDomain msg) => msg == "types other than final function types without supertypes"
  | _ => false

#guard rejected { types := [⟨[coreMember ⟨0⟩, coreMember ⟨1⟩]⟩] }
#guard rejected { types := [⟨[⟨true, [], .struct [⟨.var, .val (.ref ⟨true, .typeIdx ⟨1⟩⟩)⟩]⟩,
  coreMember ⟨0⟩]⟩] }
#guard rejected { types := [⟨[⟨true, [], .struct [⟨.const, .val (.ref ⟨false, .typeIdx ⟨1⟩⟩)⟩]⟩,
  coreMember ⟨0⟩]⟩] }
#guard rejected { types := [⟨[{ coreMember ⟨1⟩ with final_ := false }, coreMember ⟨0⟩]⟩] }
#guard rejected { types := [zero, corePair 2 (by decide)] }
#guard rejected { types := [zero, ⟨[⟨true, [], .func ⟨[], [.ref ⟨true, .typeIdx ⟨0⟩⟩]⟩⟩]⟩] }
#guard rejected { types := [zero], memories := [⟨.i32, ⟨0, none⟩⟩] }

-- Both valid self-references must also be rejected on the byte entry point.
#guard match Binary.moduleBytes { types := [Validate.StructPair.group 0 1] } with
  | .ok b => match Convert.decompileBytes b with
    | .error (.outOfDomain msg) => msg == "types other than final function types without supertypes"
    | _ => false
  | .error _ => false

-- A forward edge across groups is invalid before AST conversion.
#guard match Convert.decompile { types := [⟨[coreMember ⟨1⟩]⟩, ⟨[coreMember ⟨0⟩]⟩] } with
  | .error (.input .invalid) => true
  | _ => false

-- The singleton path keeps its original numbering.
#guard match Convert.decompile { types := [coreSingle ⟨[], []⟩] } with
  | .ok d => d == [Convert.L (.type_ (numeric ⟨[], []⟩ 0))]
  | _ => false

end
end Silmaril.Wasm.Wax.Full.Decompile.StructPair
