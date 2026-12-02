#!/usr/bin/env python3
"""Independent pure-Python DRISL CBOR + Tag-42 CID + SHA-256 round-trip checker
for Silmaril DASL assembly function objects (`silmaril/asm-function/v1`),
extensible basic IR envelopes (`silmaril/ir/v1`), and content-linked function
bags (`silmaril/function-bag/v1`).

Verifies:
1. Canonical DRISL CBOR parsing (shortest heads, definite lengths, no trailing
   bytes, strict Tag-42 DASL CIDs) and byte-for-byte re-encoding.
2. Independent FIPS 180-4 SHA-256 verification of every Tag-42 member CID link
   in the pinned SQLite 3.54.1 `-Og` leaf-pair bag and ET_REL caller/callee bag.
3. Exact logical ID, ABI/type interface, and IR envelope agreement on every
   resolved member object.
4. Negative rejection tests for non-minimal CBOR, trailing bytes, indefinite
   lengths, wrong CID codec (0x55), tampered digests, unknown versions, and
   foreign DASL payloads.
5. Optional `--check-lean` mode comparing golden bytes directly against live
   Lean evaluation of `Silmaril.Elf.Corpus.SqliteDaslBag`.
"""

from __future__ import annotations

import argparse
import base64
import dataclasses
import hashlib
import subprocess
import sys
from typing import Any


@dataclasses.dataclass(frozen=True)
class CidLink:
    cid_bytes: bytes

    @property
    def codec(self) -> int:
        return self.cid_bytes[1]

    @property
    def digest(self) -> bytes:
        return self.cid_bytes[4:]

    def base32(self) -> str:
        return "b" + base64.b32encode(self.cid_bytes).decode("ascii").lower().rstrip("=")


class DrislError(ValueError):
    pass


def _encode_head(major: int, val: int) -> bytes:
    if val < 0:
        raise DrislError(f"negative head argument {val}")
    prefix = major << 5
    if val < 24:
        return bytes([prefix | val])
    if val < 0x100:
        return bytes([prefix | 24, val])
    if val < 0x10000:
        return bytes([prefix | 25]) + val.to_bytes(2, "big")
    if val < 0x100000000:
        return bytes([prefix | 26]) + val.to_bytes(4, "big")
    if val < (1 << 64):
        return bytes([prefix | 27]) + val.to_bytes(8, "big")
    raise DrislError(f"head argument out of range: {val}")


def _decode_head(buf: bytes, pos: int) -> tuple[int, int, int]:
    if pos >= len(buf):
        raise DrislError("unexpected EOF")
    b = buf[pos]
    major = b >> 5
    ai = b & 0x1F
    pos += 1
    if ai < 24:
        return major, ai, pos
    if ai == 24:
        if pos + 1 > len(buf):
            raise DrislError("truncated 1-byte arg")
        val = buf[pos]
        if val < 24:
            raise DrislError("non-minimal 1-byte arg")
        return major, val, pos + 1
    if ai == 25:
        if pos + 2 > len(buf):
            raise DrislError("truncated 2-byte arg")
        val = int.from_bytes(buf[pos : pos + 2], "big")
        if val < 0x100:
            raise DrislError("non-minimal 2-byte arg")
        return major, val, pos + 2
    if ai == 26:
        if pos + 4 > len(buf):
            raise DrislError("truncated 4-byte arg")
        val = int.from_bytes(buf[pos : pos + 4], "big")
        if val < 0x10000:
            raise DrislError("non-minimal 4-byte arg")
        return major, val, pos + 4
    if ai == 27:
        if pos + 8 > len(buf):
            raise DrislError("truncated 8-byte arg")
        val = int.from_bytes(buf[pos : pos + 8], "big")
        if val < 0x100000000:
            raise DrislError("non-minimal 8-byte arg")
        return major, val, pos + 8
    raise DrislError(f"indefinite or reserved additional info {ai}")


def _validate_dasl_cid(payload: bytes) -> CidLink:
    if len(payload) != 37 or payload[0] != 0x00:
        raise DrislError("tag-42 payload must start with 0x00 and be 37 bytes for DASL CID")
    cid = payload[1:]
    if cid[0] != 0x01 or cid[1] not in (0x55, 0x71) or cid[2] != 0x12 or cid[3] != 0x20:
        raise DrislError(f"invalid DASL CID header: {cid[:4].hex()}")
    if len(cid[4:]) != 32:
        raise DrislError("invalid SHA-256 digest length")
    return CidLink(cid)


def decode_drisl(buf: bytes) -> Any:
    def _rec(pos: int) -> tuple[Any, int]:
        major, val, pos = _decode_head(buf, pos)
        if major == 0:
            if val >= (1 << 63):
                raise DrislError("signed i64 overflow")
            return val, pos
        if major == 1:
            n = -1 - val
            if n < -(1 << 63):
                raise DrislError("signed i64 underflow")
            return n, pos
        if major == 2:
            if pos + val > len(buf):
                raise DrislError("truncated byte string")
            return buf[pos : pos + val], pos + val
        if major == 3:
            if pos + val > len(buf):
                raise DrislError("truncated text string")
            raw = buf[pos : pos + val]
            try:
                return raw.decode("utf-8"), pos + val
            except UnicodeDecodeError as exc:
                raise DrislError("invalid UTF-8") from exc
        if major == 4:
            items = []
            for _ in range(val):
                item, pos = _rec(pos)
                items.append(item)
            return items, pos
        if major == 5:
            out = {}
            prev_key_enc = None
            for _ in range(val):
                k, pos = _rec(pos)
                if not isinstance(k, str):
                    raise DrislError("non-string map key")
                k_enc = encode_drisl(k)
                if prev_key_enc is not None and k_enc <= prev_key_enc:
                    raise DrislError("unsorted or duplicate map keys")
                prev_key_enc = k_enc
                v, pos = _rec(pos)
                out[k] = v
            return out, pos
        if major == 6:
            if val != 42:
                raise DrislError(f"forbidden CBOR tag {val}")
            inner, pos = _rec(pos)
            if not isinstance(inner, bytes):
                raise DrislError("tag-42 content must be bytes")
            return _validate_dasl_cid(inner), pos
        if major == 7:
            if val == 20:
                return False, pos
            if val == 21:
                return True, pos
            if val == 22:
                return None, pos
            raise DrislError(f"forbidden simple value / float {val}")
        raise DrislError(f"unknown major type {major}")

    val, end = _rec(0)
    if end != len(buf):
        raise DrislError(f"trailing bytes: {len(buf) - end}")
    return val


def encode_drisl(val: Any) -> bytes:
    if isinstance(val, bool):
        return bytes([0xF5 if val else 0xF4])
    if val is None:
        return bytes([0xF6])
    if isinstance(val, int):
        if val >= 0:
            if val >= (1 << 63):
                raise DrislError("signed i64 overflow")
            return _encode_head(0, val)
        if val < -(1 << 63):
            raise DrislError("signed i64 underflow")
        return _encode_head(1, -1 - val)
    if isinstance(val, bytes):
        return _encode_head(2, len(val)) + val
    if isinstance(val, str):
        raw = val.encode("utf-8")
        return _encode_head(3, len(raw)) + raw
    if isinstance(val, list):
        return _encode_head(4, len(val)) + b"".join(encode_drisl(x) for x in val)
    if isinstance(val, dict):
        items = sorted(((encode_drisl(k), v) for k, v in val.items()), key=lambda kv: kv[0])
        return _encode_head(5, len(items)) + b"".join(k_enc + encode_drisl(v) for k_enc, v in items)
    if isinstance(val, CidLink):
        payload = b"\x00" + val.cid_bytes
        return _encode_head(6, 42) + _encode_head(2, len(payload)) + payload
    raise DrislError(f"unsupported value type: {type(val)}")


def sha256_object_cid(raw: bytes) -> CidLink:
    return CidLink(bytes([0x01, 0x71, 0x12, 0x20]) + hashlib.sha256(raw).digest())


def check_bag_resolution(bag_wire: bytes, store: dict[bytes, bytes], allow_opaque: bool) -> dict[str, Any]:
    bag = decode_drisl(bag_wire)
    if encode_drisl(bag) != bag_wire:
        raise DrislError("bag wire did not re-encode identically")
    if not isinstance(bag, list) or len(bag) != 2 or bag[0] != "silmaril/function-bag/v1":
        raise DrislError(f"unexpected bag schema tag: {bag[0] if isinstance(bag, list) and bag else bag}")
    body = bag[1]
    if not isinstance(body, list) or len(body) != 8:
        raise DrislError("invalid bag body arity")
    bag_name, _prov, members, _wires, _imports, exports, _residual, _anns = body
    resolved = {}
    for entry in members:
        logical_id, declared_type, link = entry
        if not isinstance(link, CidLink) or link.codec != 0x71:
            raise DrislError(f"member {logical_id}: link must be DRISL object CID (0x71)")
        if link.cid_bytes not in store:
            raise DrislError(f"member {logical_id}: dangling link {link.base32()}")
        fn_wire = store[link.cid_bytes]
        expected_cid = sha256_object_cid(fn_wire)
        if expected_cid != link:
            raise DrislError(f"member {logical_id}: SHA-256 CID mismatch")
        fn = decode_drisl(fn_wire)
        if encode_drisl(fn) != fn_wire:
            raise DrislError(f"member {logical_id}: function wire did not re-encode identically")
        if not isinstance(fn, list) or len(fn) != 2 or fn[0] != "silmaril/asm-function/v1":
            raise DrislError(f"member {logical_id}: foreign or invalid function schema")
        fn_id, fn_type, _fn_prov, fn_impl, _claims, _fn_anns = fn[1]
        if fn_id != logical_id:
            raise DrislError(f"member {logical_id}: logical ID mismatch ({fn_id})")
        if fn_type != declared_type:
            raise DrislError(f"member {logical_id}: declared ABI/type interface mismatch")
        # Check IR envelope if present
        ir_env = None
        if fn_impl[0] == "ir":
            ir_env = fn_impl[1]
        elif fn_impl[0] == "paired":
            ir_env = fn_impl[4]
        if ir_env is not None:
            if ir_env[0] != "silmaril/ir/v1":
                raise DrislError(f"member {logical_id}: unexpected IR envelope version {ir_env[0]}")
            dialect = ir_env[1][0]
            if dialect == "silmaril/ir/opaque/v1" and not allow_opaque:
                raise DrislError(f"member {logical_id}: opaque IR rejected under strict policy")
            if dialect not in (
                "silmaril/ir/scalar-expr/v1",
                "silmaril/ir/scalar-cfg/v1",
                "silmaril/ir/opaque/v1",
            ):
                raise DrislError(f"member {logical_id}: unknown IR dialect {dialect}")
            if ir_env[1][2] != fn_type[0]:
                raise DrislError(f"member {logical_id}: IR TypeSig disagrees with FuncType.typeSig")
        resolved[tuple(logical_id)] = (link.base32(), fn_type, fn_impl[0])
    for exp in exports:
        _port, tgt, _from_site, _sym, exp_type = exp
        if tuple(tgt) not in resolved:
            raise DrislError(f"export target {tgt} missing from members")
        if resolved[tuple(tgt)][1] != exp_type:
            raise DrislError(f"export interface disagrees with resolved member {tgt}")
    return {"bag_name": bag_name, "members": resolved}


# Pinned golden canonical DRISL wire fixtures matching `Silmaril.Elf.Corpus.SqliteDaslBag`.
GOLDEN = {
    "threadsafeCid": "bafyreih5v53r55idq22z3mh6obzhftlh5n3pvmwhn4znwfp3ch577pvyvq",
    "threadsafeWireHex": (
        "82781873696c6d6172696c2f61736d2d66756e6374696f6e2f7631868200190b2683828081636933328866"
        "7379737636348081836372656763726178182081637261788f637262786372637863726478637273696372"
        "64696372627063727370627238627239637231306372313163723132637231336372313463723135f4646e"
        "6f6e65817072657475726e2d736c6f742d6f6e6c7981826e73716c6974652d70726f66696c656b6763632d"
        "4f672d6c6561668264736f6d65877840326238313461323230623365666265653165303039353466663664"
        "633865393332653439323937616563613062396564636539356437626335643735313761367273716c6974"
        "65335f74687265616473616665181a1a0001cb2e1a0001cb2e066673686172656485667061697265646678"
        "38365f363446b801000000c3f4826e73696c6d6172696c2f69722f763186781a73696c6d6172696c2f6972"
        "2f7363616c61722d657870722f76310182808163693332816e707572652d6e6f2d6d656d2f76318269636f"
        "6e73742d693332018081846f6c65616e2d7468656f72656d2f7631783d53696c6d6172696c2e456c662e43"
        "6f727075732e53716c6974654c6561665365616d2e6f675f746872656164736166655f6f665f6578654c6f"
        "61646564f67835466972737452657475726e202b204f70656e39202b20434c492e5838364c696e75782066"
        "726f6d2044796e2e4578654c6f6164656480"
    ),
    "get4Cid": "bafyreibteodd23teogfcrebpwyaqruuqx4jlo6decwhwshpigklbwke7wy",
    "get4WireHex": (
        "82781873696c6d6172696c2f61736d2d66756e6374696f6e2f763186820019050e83828163707472816369"
        "3332886673797376363481836372656763726469184081836372656763726178182081637261788f637262"
        "78637263786372647863727369637264696372627063727370627238627239637231306372313163723132"
        "637231336372313463723135f469726561642d6f6e6c79817072657475726e2d736c6f742d6f6e6c798182"
        "6e73716c6974652d70726f66696c65726763632d4f672d6275666665722d6c6561668264736f6d65877840"
        "32623831346132323062336566626565316530303935346666366463386539333265343932393761656361"
        "3062396564636539356437626335643735313761366f73716c697465334765743462797465181a1a00029c"
        "411a00029c4105667368617265648566706169726564667838365f3634458b070fc8c3f4826e73696c6d61"
        "72696c2f69722f763186781a73696c6d6172696c2f69722f7363616c61722d657870722f76310182816370"
        "747281636933328082676273776170333282696c6f61642d6c6533328265706172616d008081846f6c6561"
        "6e2d7468656f72656d2f7631783753696c6d6172696c2e456c662e436f727075732e53716c6974654c6561"
        "665365616d2e6f675f676574345f6f665f6578654c6f61646564f6782a4275666665724c6561662e456666"
        "656374202e676574342066726f6d2044796e2e4578654c6f6164656480"
    ),
    "ogLeafPairBagCid": "bafyreicaqyx4ublngnygbe6t4va2lrckssjlnuy3twxwyx4sv6nqs5v2li",
    "ogLeafPairBagWireHex": (
        "82781873696c6d6172696c2f66756e6374696f6e2d6261672f763188781873716c6974652d333534312d6f"
        "672d6c6561662d706169728264736f6d658378403262383134613232306233656662656531653030393534"
        "66663664633865393332653439323937616563613062396564636539356437626335643735313761367822"
        "7838362d6578742d73657175656e7469616c2d66697273742d72657475726e2f7631782173716c6974652d"
        "333534312d6f672d746872656164736166652d676574342f76318283820019050e83828163707472816369"
        "3332886673797376363481836372656763726469184081836372656763726178182081637261788f637262"
        "78637263786372647863727369637264696372627063727370627238627239637231306372313163723132"
        "637231336372313463723135f469726561642d6f6e6c79817072657475726e2d736c6f742d6f6e6c798182"
        "6e73716c6974652d70726f66696c65726763632d4f672d6275666665722d6c656166d82a58250001711220"
        "3323863d6e64718a28902fb60108d290bf12b77864158f691de832961b289fb6838200190b268382808163"
        "69333288667379737636348081836372656763726178182081637261788f63726278637263786372647863"
        "72736963726469637262706372737062723862723963723130637231316372313263723133637231346372"
        "3135f4646e6f6e65817072657475726e2d736c6f742d6f6e6c7981826e73716c6974652d70726f66696c65"
        "6b6763632d4f672d6c656166d82a58250001711220fdaf771ef50386b59db0fe707272cd67eb76fab2c76f"
        "32db15fb11fbffbeb8ac808082856f73716c697465334765743462797465820019050ef66f73716c697465"
        "33476574346279746583828163707472816369333288667379737636348183637265676372646918408183"
        "6372656763726178182081637261788f637262786372637863726478637273696372646963726270637273"
        "70627238627239637231306372313163723132637231336372313463723135f469726561642d6f6e6c7981"
        "7072657475726e2d736c6f742d6f6e6c7981826e73716c6974652d70726f66696c65726763632d4f672d62"
        "75666665722d6c656166857273716c697465335f746872656164736166658200190b26f67273716c697465"
        "335f7468726561647361666583828081636933328866737973763634808183637265676372617818208163"
        "7261788f637262786372637863726478637273696372646963726270637273706272386272396372313063"
        "72313163723132637231336372313463723135f4646e6f6e65817072657475726e2d736c6f742d6f6e6c79"
        "81826e73716c6974652d70726f66696c656b6763632d4f672d6c6561668081826f736f757263652d617274"
        "696661637478256c696273716c697465332e736f202853514c69746520332e35342e3120474343202d4f6729"
    ),
    "validJulianDayCid": "bafyreibfdxns4hyzmcaqm4j2adr4ywphzzmaxgcrobu5cabzyra76pjo74",
    "validJulianDayWireHex": (
        "82781873696c6d6172696c2f61736d2d66756e6374696f6e2f763186820018198382816369363481636933"
        "32886673797376363481836372656763726469184081836372656763726178182081637261788f63726278"
        "63726378637264786372736963726469637262706372737062723862723963723130637231316372313263"
        "7231336372313463723135f5646e6f6e65817072657475726e2d736c6f742d6f6e6c7981826e73716c6974"
        "652d70726f66696c657565742d72656c2d726574656e74696f6e2d6c656166f68566706169726564667838"
        "365f36345448b8fffd721040a601004839f80f93c00fb6c0c3f4826e73696c6d6172696c2f69722f763186"
        "781973696c6d6172696c2f69722f7363616c61722d6366672f7631018281636936348163693332816a6163"
        "79636c69632f763183840081820063693634828301636936348269636f6e73742d6936341b0001a6401072"
        "fdff830264626f6f6c8463756c656377363400018667636f6e642d62720201800280840180818303636933"
        "328269636f6e73742d69333201826372657403840280818304636933328269636f6e73742d693332008263"
        "726574048081846f6c65616e2d7468656f72656d2f7631783053696c6d6172696c2e456c662e436f727075"
        "732e53716c6974654a756c69616e4461792e66697273745f72657475726ef6782646697273745265747572"
        "6e206d61746368696e67204461746554696d652e76616c6964494a4480"
    ),
    "computeYMDCid": "bafyreiddzi3bcrldzktzenr64h3zsfdsp4sqwgctquwindya7lukxi3dpq",
    "computeYMDWireHex": (
        "82781873696c6d6172696c2f61736d2d66756e6374696f6e2f763186820119043783828163707472808866"
        "73797376363481836372656763726469184080896372617863726378637264786372736963726469627238"
        "62723963723130637231318763726278637262706372737063723132637231336372313463723135f56a72"
        "6561642d7772697465826b6672616d652d6279746573184081826e73716c6974652d70726f66696c657265"
        "742d72656c2d63616c6c2d77696e646f77f682626972826e73696c6d6172696c2f69722f7631867573696c"
        "6d6172696c2f69722f6f70617175652f76310182816370747280808278476f6e6c79207468652063616c6c"
        "2077696e646f77206174202b30783164206973207472616e736c6174656420696e2053716c6974654a756c"
        "69616e4461792e4261672e43616c6c6d7838362d36342f65742d72656c8081846f6c65616e2d7468656f72"
        "656d2f7631783153696c6d6172696c2e456c662e436f727075732e53716c6974654a756c69616e4461792e"
        "4261672e43616c6c2e6c696e6bf678367769746e657373656420504333322063616c6c2068616e646f6666"
        "206174202b3078316420746f2076616c69644a756c69616e44617980"
    ),
    "julianDayCallBagCid": "bafyreifqqrq26omavj7zwkyfmkxacyspzjnjl3cuwi3ah3gif44nfvxb24",
    "julianDayCallBagWireHex": (
        "82781873696c6d6172696c2f66756e6374696f6e2d6261672f763188781f73716c6974652d333534312d6a"
        "756c69616e2d6461792d63616c6c2d626167f6828382001819838281636936348163693332886673797376"
        "363481836372656763726469184081836372656763726178182081637261788f6372627863726378637264"
        "78637273696372646963726270637273706272386272396372313063723131637231326372313363723134"
        "63723135f5646e6f6e65817072657475726e2d736c6f742d6f6e6c7981826e73716c6974652d70726f6669"
        "6c657565742d72656c2d726574656e74696f6e2d6c656166d82a58250001711220251ddb2e1f1960810671"
        "3a00e3cc59e7ce580b98517069d10039c441ff3d2eff838201190437838281637074728088667379737636"
        "34818363726567637264691840808963726178637263786372647863727369637264696272386272396372"
        "3130637231318763726278637262706372737063723132637231336372313463723135f56a726561642d77"
        "72697465826b6672616d652d6279746573184081826e73716c6974652d70726f66696c657265742d72656c"
        "2d63616c6c2d77696e646f77d82a5825000171122063ca36114563caa792363ee1f79914727f250b185385"
        "2c868f00fae8aba3637c81848201190437181d820018196463616c6c8187781e636f6d70757465594d442b"
        "30783132623a6461746574696d654572726f72820119043719012b8264736f6d6582021904356d64617465"
        "74696d654572726f7283828163707472808866737973763634818363726567637264691840808963726178"
        "63726378637264786372736963726469627238627239637231306372313187637262786372627063727370"
        "63723132637231336372313463723135f56a726561642d7772697465826b6672616d652d62797465731840"
        "80647461696c81856e76616c69644a756c69616e44617982001819f66e76616c69644a756c69616e446179"
        "83828163693634816369333288667379737636348183637265676372646918408183637265676372617818"
        "2081637261788f637262786372637863726478637273696372646963726270637273706272386272396372"
        "31306372313163723132637231336372313463723135f5646e6f6e65817072657475726e2d736c6f742d6f"
        "6e6c7981826e73716c6974652d70726f66696c657565742d72656c2d726574656e74696f6e2d6c65616681"
        "8401781c636f6d70757465594d442d756e7472616e736c617465642d626f6479f678456279746573206f75"
        "747369646520746865202b3078316420504333322063616c6c2077696e646f772072656d61696e20756e74"
        "72616e736c6174656420726573696475616c80"
    ),
}


def expect_error(label: str, fn) -> None:
    try:
        fn()
    except DrislError:
        return
    raise AssertionError(f"expected DrislError for {label}, but succeeded")


def verify_against_lean() -> None:
    snippet = """
import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
import Silmaril.Formats.Cbor.Drisl.Cid.Defs
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Dasl
def toHex (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.flatMap fun b =>
    [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])
def cidStr (c : Wire.Cid) : String := (Cid.codec .dasl).render c
#eval IO.println s!"threadsafeCid={cidStr threadsafeCid}"
#eval IO.println s!"threadsafeWireHex={toHex threadsafeWire}"
#eval IO.println s!"get4Cid={cidStr get4Cid}"
#eval IO.println s!"get4WireHex={toHex get4Wire}"
#eval IO.println s!"ogLeafPairBagCid={cidStr ogLeafPairBagCid}"
#eval IO.println s!"ogLeafPairBagWireHex={toHex ogLeafPairBagWire}"
#eval IO.println s!"validJulianDayCid={cidStr validJulianDayCid}"
#eval IO.println s!"validJulianDayWireHex={toHex validJulianDayWire}"
#eval IO.println s!"computeYMDCid={cidStr computeYMDCid}"
#eval IO.println s!"computeYMDWireHex={toHex computeYMDWire}"
#eval IO.println s!"julianDayCallBagCid={cidStr julianDayCallBagCid}"
#eval IO.println s!"julianDayCallBagWireHex={toHex julianDayCallBagWire}"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        text=True,
        capture_output=True,
        check=True,
    )
    observed = {}
    for line in proc.stdout.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            observed[k.strip()] = v.strip()
    for key, expected in GOLDEN.items():
        if observed.get(key) != expected:
            raise AssertionError(f"Lean/Python golden mismatch for {key}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-lean", action="store_true", help="Cross-check golden bytes against live Lean")
    args = parser.parse_args()

    ts_wire = bytes.fromhex(GOLDEN["threadsafeWireHex"])
    g4_wire = bytes.fromhex(GOLDEN["get4WireHex"])
    og_bag_wire = bytes.fromhex(GOLDEN["ogLeafPairBagWireHex"])
    vj_wire = bytes.fromhex(GOLDEN["validJulianDayWireHex"])
    cy_wire = bytes.fromhex(GOLDEN["computeYMDWireHex"])
    jd_bag_wire = bytes.fromhex(GOLDEN["julianDayCallBagWireHex"])

    # 1. Verify exact SHA-256 Base32 CIDs match Lean
    for name, wire, expected_b32 in [
        ("threadsafe", ts_wire, GOLDEN["threadsafeCid"]),
        ("get4", g4_wire, GOLDEN["get4Cid"]),
        ("ogLeafPairBag", og_bag_wire, GOLDEN["ogLeafPairBagCid"]),
        ("validJulianDay", vj_wire, GOLDEN["validJulianDayCid"]),
        ("computeYMD", cy_wire, GOLDEN["computeYMDCid"]),
        ("julianDayCallBag", jd_bag_wire, GOLDEN["julianDayCallBagCid"]),
    ]:
        cid = sha256_object_cid(wire)
        assert cid.base32() == expected_b32, f"{name} CID mismatch: {cid.base32()} != {expected_b32}"

    # 2. Positive end-to-end bag resolution + SHA-256 + DRISL canonical round-trip
    og_store = {
        sha256_object_cid(g4_wire).cid_bytes: g4_wire,
        sha256_object_cid(ts_wire).cid_bytes: ts_wire,
    }
    og_res = check_bag_resolution(og_bag_wire, og_store, allow_opaque=False)
    assert og_res["bag_name"] == "sqlite-3541-og-leaf-pair"
    assert set(og_res["members"].keys()) == {(0, 1294), (0, 2854)}

    jd_store = {
        sha256_object_cid(vj_wire).cid_bytes: vj_wire,
        sha256_object_cid(cy_wire).cid_bytes: cy_wire,
    }
    expect_error("opaque IR in julianDayCallBag under strict", lambda: check_bag_resolution(jd_bag_wire, jd_store, allow_opaque=False))
    jd_res = check_bag_resolution(jd_bag_wire, jd_store, allow_opaque=True)
    assert jd_res["bag_name"] == "sqlite-3541-julian-day-call-bag"
    assert set(jd_res["members"].keys()) == {(0, 25), (1, 1079)}

    # 3. Negative wire / schema / link / integrity mutations
    expect_error("trailing byte", lambda: decode_drisl(ts_wire + b"\x00"))
    expect_error("indefinite-length CBOR", lambda: decode_drisl(b"\x9f\xff"))
    expect_error("non-minimal uint 0", lambda: decode_drisl(b"\x18\x00"))
    expect_error("dangling link", lambda: check_bag_resolution(og_bag_wire, {}, allow_opaque=False))

    tampered_store = dict(og_store)
    tampered_store[sha256_object_cid(g4_wire).cid_bytes] = ts_wire
    expect_error("tampered bytes / digest mismatch", lambda: check_bag_resolution(og_bag_wire, tampered_store, allow_opaque=False))

    foreign_wire = encode_drisl(["silmaril/call-graph/v1", [["0" * 64, "m/v1", "s/v1"], [], []]])
    foreign_cid = sha256_object_cid(foreign_wire)
    og_decoded = decode_drisl(og_bag_wire)
    og_decoded[1][2][0][2] = foreign_cid
    foreign_bag_wire = encode_drisl(og_decoded)
    expect_error(
        "foreign CallGraph payload at member CID",
        lambda: check_bag_resolution(foreign_bag_wire, {foreign_cid.cid_bytes: foreign_wire, **og_store}, allow_opaque=False),
    )

    raw_blob_cid = CidLink(bytes([0x01, 0x55, 0x12, 0x20]) + hashlib.sha256(g4_wire).digest())
    og_raw_decoded = decode_drisl(og_bag_wire)
    og_raw_decoded[1][2][0][2] = raw_blob_cid
    raw_bag_wire = encode_drisl(og_raw_decoded)
    expect_error(
        "raw blob CID (0x55) in member slot",
        lambda: check_bag_resolution(raw_bag_wire, {raw_blob_cid.cid_bytes: g4_wire, **og_store}, allow_opaque=False),
    )

    bad_ver_wire = encode_drisl(["silmaril/function-bag/v99", []])
    expect_error("unknown bag version tag", lambda: check_bag_resolution(bad_ver_wire, og_store, allow_opaque=False))

    if args.check_lean:
        verify_against_lean()

    print("OK: independent DRISL + SHA-256 CID + schema + negative mutation checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
