module

import Silmaril.Formats.Tar.Wire.Thms
meta import Silmaril.Formats.Tar.Wire.Defs

namespace Silmaril.Formats.Tar.Wire

private def maxMode := 8 ^ 7 - 1

private def sample : List UInt8 :=
  (encodeHeader { name := "letter", mode := maxMode }).getD []

private def update (off : Nat) (field : List UInt8) : ByteArray :=
  let raw := sample.take off ++ field ++ sample.drop (off + field.length)
  (raw.take 148 ++ checksumField (headerChecksum raw) ++ raw.drop 156).toByteArray

#guard (header? sample.toByteArray).bind Header.mode? == some maxMode
#guard (encodeHeader { name := "letter", mode := maxMode + 1 }).isNone
#guard (header? (update 100 (utf8 "    701 "))).bind Header.mode? == some 449
#guard (header? (update 100 (utf8 "0000080 "))).map Header.mode? == some none
#guard (header? (update 100 (List.replicate 8 255))).map Header.mode? == some none
#guard (header? (update 156 [103])).map Header.signature == some .paxGlobal
#guard (header? (update 508 [116, 97, 114, 0])).map Header.signature == some .star
#guard (header? (update 263 [48, 49])).isNone
#guard (header? (sample.set 148 56).toByteArray).isNone
#guard (header? (List.replicate 512 0).toByteArray).isNone

private def records := utf8 "8 k=é=\n7 k=\nx\n06 k=\n"

#guard (pax? records).map (·.flatMap PaxRecord.bytes) == some records
#guard (pax? records).map (·.map PaxRecord.value) == some [utf8 "é=", utf8 "\nx", []]
#guard pax? [] == some []
#guard ["0 k=x\n", "9 k=x\n", "6 k=x", "6 k=z!", "6 =ab\n", "6 key\n", "6+k=x\n",
        "6 k=x\nZ", "999999999999999999999999 k=x\n"].all (fun x => (pax? (utf8 x)).isNone)

end Silmaril.Formats.Tar.Wire
