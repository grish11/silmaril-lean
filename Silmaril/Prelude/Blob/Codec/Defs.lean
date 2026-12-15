module

public import Silmaril.Prelude.Blob.Defs

/-! # Serialization under a specified codec -/

@[expose] public section

namespace Silmaril.Blob

universe u v
variable {V : Type v} {S : Type u}

/-- An encoding policy. Determinacy alone gives no inverse. -/
structure Codec (V : Type v) where
  encode : V → ByteArray

/-- The byte interpretation belongs to this codec-indexed carrier. -/
structure Encoded (codec : Codec V) where
  value : V

def Codec.pack (codec : Codec V) (v : V) : Encoded codec := ⟨v⟩

def Encoded.contents {codec : Codec V} (e : Encoded codec) : ByteArray :=
  codec.encode e.value

instance {codec : Codec V} : Image (Encoded codec) := imageOfBytes Encoded.contents
instance {codec : Codec V} : Bytes (Encoded codec) := Bytes.ofFn Encoded.contents

/-- The serialized carrier has exactly the encoded bytes. -/
abbrev Serialize [Image S] (codec : Codec V) (v : V) (s : S) :=
  CanonImage s (ofBytes (codec.encode v))

/-- Optional extra law for a lossless codec. Other inputs may be rejected. -/
class Decoder (codec : Codec V) where
  decode? : ByteArray → Option V
  roundtrip : ∀ v, decode? (codec.encode v) = some v

end Silmaril.Blob
