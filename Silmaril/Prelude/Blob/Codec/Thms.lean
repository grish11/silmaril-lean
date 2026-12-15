module

public import Silmaril.Prelude.Blob.Codec.Defs
public import Silmaril.Prelude.Blob.Thms

public section

namespace Silmaril.Blob

universe u v
variable {V : Type v} {S : Type u} {codec : Codec V}

theorem Codec.serialize_pack (codec : Codec V) (v : V) : Serialize codec v (codec.pack v) :=
  Bytes.spec _

theorem serialize_iff_bytes [Image S] [Bytes S] (codec : Codec V) (v : V) (s : S) :
    Serialize codec v s ↔ bytes s = codec.encode v :=
  ⟨fun h => Blob.ofBytes_inj.1 (h.only (Bytes.spec s).mem), fun e => by
    rw [Serialize, ← e]; exact Bytes.spec s⟩

theorem Serialize.decode [Image S] [Bytes S] [Decoder codec] {v : V} {s : S}
    (h : Serialize codec v s) : Decoder.decode? codec (bytes s) = some v := by
  rw [(serialize_iff_bytes codec v s).1 h, Decoder.roundtrip]

theorem Decoder.encode_injective [Decoder codec] : Function.Injective codec.encode :=
  fun _ _ e => Option.some.inj ((roundtrip (codec := codec) _).symm.trans
    ((congrArg (decode? codec) e).trans (roundtrip _)))

end Silmaril.Blob
