module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- A Core struct with one immutable nullable reference to the given absolute index. -/
def coreMember (i : Wasm.TypeIdx) : Wasm.SubType :=
  ⟨true, [], .struct [⟨.const, .val (.ref ⟨true, .typeIdx i⟩)⟩]⟩

/-- Both absolute indices fit u32. Neither index is truncated. -/
def corePair (n : Nat) (hn : n + 1 < 2 ^ 32) : Wasm.RecType :=
  ⟨[coreMember ⟨⟨n + 1, hn⟩⟩, coreMember ⟨⟨n, Nat.lt_trans (Nat.lt_succ_self n) hn⟩⟩]⟩

/-- The exact Core table. The size estimate supplies the index bound. -/
def coreModule (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) : Wasm.Module :=
  let h := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (module_counts pre post hs).2.2
  { types := pre.map coreSingle ++ corePair pre.length h :: post.map coreSingle }

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
