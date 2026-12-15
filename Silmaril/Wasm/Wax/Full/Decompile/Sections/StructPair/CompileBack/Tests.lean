module

meta import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack

open Binary.Decode.NumericGroups

meta section

private def typesOnly (m w : Wasm.Module) : Bool :=
  m.types == w.types && m.imports.isEmpty && m.funcs.isEmpty && m.tags.isEmpty &&
    m.tables.isEmpty && m.memories.isEmpty && m.globals.isEmpty && m.exports.isEmpty &&
    m.start.isNone && m.elems.isEmpty && m.data.isEmpty

/-- Check the actual located parse, plain payload writer and named source compiler. -/
private def square (pre post : List Signature) : Bool := Id.run do
  if hs : payloadBound pre post < 2 ^ 32 then
    let b := typesBytes pre post
    let w := coreModule pre post hs
    let .ok d := Convert.decompileBytes b | return false
    let .ok s := Render.render d | return false
    let .ok p := frontEnd {} s.toUTF8 | return false
    let .ok m := RoundTrip.compileCore p | return false
    let .ok o := Pipeline.toOutput {} p | return false
    let .ok plain := Binary.moduleBytes o.payload | return false
    let .ok named := Pipeline.compile {} s.toUTF8 | return false
    let .ok v := Input.ofBytes named | return false
    let n := pre.length
    let ns := o.metadata.names
    let .ok body := Binary.run (Binary.MultiFnFrame.nameBody ns true) | return false
    let suffix := Binary.MultiFnFrame.nameSecBytes body.bytes.toList
    return relocModule Loc.dummy p == d && p != d && typesOnly m w && plain.data == b.data &&
      ns.types == (List.range (n + 2 + post.length)).map (fun i => (i, Convert.typeName i)) &&
      ns.fields.contains (n, [(0, "next")]) && ns.fields.contains (n + 1, [(0, "next")]) &&
      named.data == b.data ++ suffix.toArray &&
      named.size > b.size && named.data.toList.take b.size == b.data.toList &&
      named.data[b.size]? == some 0 && typesOnly v.module w && v.type == ⟨[], []⟩
  else return false

#guard square [] []
-- A 32-byte name body adds a 39-byte custom section to the 23-byte input.
#guard (typesBytes [] []).size == 23 &&
  ((Render.render (ast [] [])).toOption.bind fun s =>
    (Pipeline.compile {} s.toUTF8).toOption.map ByteArray.size) == some 62
#guard square [⟨[.int .i32, .float .f64], [.int .i64, .float .f32]⟩] [⟨[], []⟩]
-- 128 groups and 129 slots, crossing the signed index boundary at 64.
#guard square (List.replicate 63 ⟨[.int .i32], []⟩) (List.replicate 64 ⟨[], [.float .f64]⟩)

-- A split group and a duplicate declaration cannot replace the rendered group.
#guard (Pipeline.compile {} "type t_0 = { next: &?t_1 }; type t_1 = { next: &?t_0 };".toUTF8).toOption.isNone
#guard (Pipeline.compile {} "rec { type t_0 = { next: &?t_0 }; type t_0 = { next: &?t_0 }; }".toUTF8).toOption.isNone

end
end Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack
