# Typed byte fields

Import [the field codecs](../../Silmaril/Prelude/ByteStruct/Codec/Thms.lean)
and open `Silmaril` and `Silmaril.ByteStruct`. Use `Blob.bytes x` to encode
a value, `decode? T bytes` to decode a whole input, or `project? T span bytes`
to decode a checked slice.

```lean
example (x : Int64) : decode? Int64 (Blob.bytes x) = some x := decode_bytes x

example (b : ByteArray) (x : Int16)
    (h : Blob.segment? ⟨2, 2⟩ b = some (Blob.bytes x)) :
    project? Int16 ⟨2, 2⟩ b = some x := project_of_segment? h
```

| Field type | Encoded bytes | Default alignment |
| --- | --- | --- |
| `UInt8`, `Int8` | 1 | 1 |
| `UInt16`, `Int16` | 2 | 2 |
| `UInt32`, `Int32` | 4 | 4 |
| `UInt64`, `Int64` | 8 | 8 |
| `Silmaril.UInt128`, `Silmaril.Int128` | 16 | 16 |
| `Blob.FixedBytes n` | Exactly `n` | 1 |
| `ByteArray` | The entire payload | 1 |

Integers are little-endian. Signed values use two's complement. The two
128-bit types wrap `BitVec 128`. They support literals and wrapping conversions
through `UInt128.ofNat` / `toNat` and `Int128.ofInt` / `toInt`.
`IntegerLE.decode_eq_none` rejects every width mismatch.
`IntegerLE.decode_eq_some` characterizes a successful decode by exact byte
equality. For a variable byte field, the caller supplies the extent in the
span. There is no length prefix. An empty span at the end succeeds.
An overrun returns `none`.

## Placement and representation

`Alignment profile T` specifies a positive alignment. For fixed-width types,
`fieldAt profile T` pairs it with `Blob.width T`. The default `field T` uses
Linux x86-64 System V [Rust scalar layout](../../Silmaril/Prelude/ScalarABI/Defs.lean).
`Alignment.ofRust` requires agreement on size. Changing the profile affects
placement only. For example, `Int64` has alignment 4 on i386 and still
serializes to eight little-endian bytes. The projector also works on unaligned
spans. No claim is made about the native memory layout of a Lean value.

To add a lossless field, supply `Blob.Image T`, `Blob.Bytes T` and
`Blob.Decoder (codec T)`. For a fixed-width integer, `IntegerLE T` derives
the decoder from a bit-pattern bijection and a proof of the byte order.
Placement uses `Blob.Sized T` or a dynamic `Blob.byteLength` separately.
`Blob.Bytes` supplies `BlobLike` and certifies the concrete bytes.
`BlobLike` alone gives a unique abstract image, with no executable byte
access or inverse. For concrete source and destination carriers,
`project_of_readBoth` turns a relational segment proof into a typed read.

## Checks

The [examples](../../Silmaril/Prelude/ByteStruct/Codec/Examples.lean) run
during elaboration. Build them with the transitive axiom audit, then
[replay](compiler-explorer.md#kernel-replay-driver) each module in Bash.

```sh
set -e
lake --wfail build +Silmaril.Prelude.ByteStruct.Codec.Axioms
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Prelude.ByteStruct.Codec Silmaril.Proofs.Prelude.ByteStruct.Codec"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```
