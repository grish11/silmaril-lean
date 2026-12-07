module

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Fnv32

/-- FNV-1a over raw octets, with multiplication reduced by the `UInt32`
carrier. No seed, text decoding or table-slot normalization is involved. -/
def word (bytes : ByteArray) : UInt32 :=
  bytes.foldl (fun word byte => (word ^^^ byte.toUInt32) * 16777619) 2166136261

end Silmaril.Languages.Starlark.Lists.Fnv32
