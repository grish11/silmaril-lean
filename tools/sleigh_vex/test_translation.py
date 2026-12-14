"""Selection, VEX interchange and fail-closed controls. No input is executed."""

import json
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

import pyvex

from . import loads, translate, translate_file
from .region import MAX_BLOCKS, MAX_CODE, U64

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parent / "ghidra-varint"


def compile_example(directory, optimization):
    exe = Path(directory) / f"example{optimization}"
    subprocess.run(
        [
            "gcc",
            f"-O{optimization}",
            "-pie" if optimization else "-no-pie",
            "-fno-stack-protector",
            HERE / "example.c",
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


def cli(*args):
    return subprocess.run(
        [sys.executable, "-m", "tools.sleigh_vex", *args],
        text=True,
        capture_output=True,
        timeout=70,
        check=False,
    )


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.exe = compile_example(tmp.name, 2)

    def test_symbol_stripped_and_raw(self):
        out = cli(self.exe, "--symbol", "fold", "--json")
        self.assertEqual(out.returncode, 0, out.stderr)
        doc = json.loads(out.stdout)
        self.assertEqual(doc["status"], "translated, unproved")
        stripped = self.exe.with_suffix(".stripped")
        subprocess.run(["strip", "--strip-all", "-o", stripped, self.exe], check=True)
        selector = ["--address", hex(doc["address"]), "--size", str(doc["size"])]
        same = cli(stripped, *selector, "--json")
        self.assertEqual(same.stdout, out.stdout, same.stderr)
        # VA selection depends only on the program headers.
        data = bytearray(stripped.read_bytes())
        data[40:48] = bytes(8)  # e_shoff
        data[58:64] = bytes(6)  # e_shentsize, e_shnum, e_shstrndx
        stripped.write_bytes(data)
        same = cli(stripped, *selector, "--json")
        self.assertEqual(same.stdout, out.stdout, same.stderr)
        same = cli(self.exe, "--raw", "--offset", str(doc["offset"]), *selector, "--json")
        self.assertEqual(same.stdout, out.stdout, same.stderr)
        self.assertNotEqual(cli(stripped, "--symbol", "fold").returncode, 0)
        path = self.exe.with_suffix(".json")
        path.write_text(out.stdout)
        view = cli(path, "--read-json")
        self.assertEqual(view.returncode, 0, view.stderr)
        self.assertIn("Ijk_Ret", view.stdout)
        self.assertIn("IMark(", view.stdout)

    def test_bad_selection(self):
        for kwargs in (
            {},
            {"address": 0},
            {"address": 0, "size": 1},
            {"symbol": "fold", "size": 1},
            {"symbol": "absent"},
            {"raw": True},
            {"offset": 1, "symbol": "fold"},
            {"raw": True, "address": 0, "offset": self.exe.stat().st_size, "size": 1},
        ):
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                translate_file(self.exe, **kwargs)

    def test_malformed_elf(self):
        data = self.exe.read_bytes()
        path = self.exe.with_suffix(".bad")
        (phoff,) = struct.unpack_from("<Q", data, 32)
        bad = [
            b"short",
            data[:63],
            data[: phoff + 55],
            data[:18] + b"\xb7\0" + data[20:],
            data[:4] + b"\x01" + data[5:],
            data[:5] + b"\x02" + data[6:],
        ]
        (phnum,) = struct.unpack_from("<H", data, 56)
        for i in range(phoff, phoff + 56 * phnum, 56):
            kind, flags = struct.unpack_from("<II", data, i)
            if kind == 1 and flags & 1:
                # Erase file backing, introduce overlapping mappings, move past EOF.
                bad += [
                    data[: i + 32] + bytes(8) + data[i + 40 :],
                    data[:phoff] + data[i : i + 56] + data[phoff + 56 :],
                    data[: i + 8] + b"\xff" * 8 + data[i + 16 :],
                ]
                break
        self.assertEqual(len(bad), 9)
        for idx, blob in enumerate(bad):
            path.write_bytes(blob)
            with self.subTest(idx=idx), self.assertRaises(ValueError):
                translate_file(path, symbol="fold")

    def test_cli_never_publishes_a_prefix(self):
        path = self.exe.with_suffix(".bin")
        path.write_bytes(bytes.fromhex("c3 48 89"))
        out = cli(path, "--raw", "--address", "0x8000", "--json")
        self.assertNotEqual(out.returncode, 0)
        self.assertEqual(out.stdout, "")
        self.assertIn("0x8001", out.stderr)
        self.assertIn("truncated", out.stderr)


class IR(unittest.TestCase):
    def test_marks_match_both_lean_fixtures(self):
        base = HERE.parents[1] / "Silmaril/Machine/Ghidra/Varint"
        for file, subdir, count in [("length.hex", "", 10), ("codec/codec.hex", "Codec", 194)]:
            data = bytes.fromhex((FIXTURES / file).read_text())
            program = translate(data, 0)
            snapshot = (base / subdir / "Fixture.lean").read_text()
            expected = [(int(a), int(n)) for a, n in re.findall(r"⟨(\d+), (\d+), ops\d+⟩", snapshot)]
            self.assertEqual(len(expected), count)
            self.assertEqual([(pc, b.size) for pc, b in program.blocks.items()], expected)
            self.assertTrue(all(isinstance(b, pyvex.IRSB) and b.typecheck() for b in program.blocks.values()))
            self.assertEqual(loads(program.json).json, program.json)

    def test_external_edges_and_high_addresses(self):
        base = 0xFFFF800000000040
        data = bytes.fromhex("e8 20000000 75 70 ff d0 ff e0 c3")
        program = translate(data, base)
        self.assertEqual(json.loads(program.json)["sha256"], sha256(data).hexdigest())
        call, cond, indirect, jump, ret = program.blocks.values()
        self.assertEqual((call.jumpkind, call.default_exit_target), ("Ijk_Call", base + 37))
        self.assertTrue(call.direct_next)
        self.assertEqual(cond.constant_jump_targets, {base + 7, base + 7 + 0x70})
        self.assertEqual([b.jumpkind for b in (indirect, jump, ret)], ["Ijk_Call", "Ijk_Boring", "Ijk_Ret"])
        self.assertTrue(all(not b.direct_next for b in (indirect, jump, ret)))

    def test_bounds(self):
        for data, addr in [
            (b"", 0),
            (b"\x90", -1),
            (b"\x90", U64),
            (b"\x90" * (MAX_CODE + 1), 0),
            (b"\x90" * (MAX_BLOCKS + 1), 0),
        ]:
            with self.subTest(size=len(data), addr=addr), self.assertRaises(ValueError):
                translate(data, addr)

    def test_unsupported(self):
        cases = {
            "0f": "truncated",
            "b801": "truncated",
            "ebff": "inside an instruction",
            "0fbcc1": "internal p-code branch",
            "48870424": "CALLOTHER",
            "8cd8": "register DS",
            "f0480101": "prefix",
            "64488b00": "prefix",
            "67668b18": "address-size",
            "660fefc0": "unsupported instruction",
            "f4": "unsupported instruction",
            "0f05": "unsupported instruction",
            "48f7f1": "unsupported instruction",
        }
        for code, reason in cases.items():
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, "0x8001.*" + reason):
                translate(bytes.fromhex("90" + code), 0x8000)

    def test_invalid_interchange(self):
        good = translate(bytes.fromhex("89f8c3"), 0x1000).json
        with self.assertRaisesRegex(ValueError, "duplicate"):
            loads('{"status":0,"status":1}')
        for change in [
            lambda b: b.update(jk="Ijk_Sys_syscall"),
            lambda b: b["stmts"].append(
                {"tag": "put", "off": 144, "data": {"tag": "const", "w": 64, "v": 9}}
            ),
            lambda b: b["stmts"][0].update(len=1),
            lambda b: b["stmts"][1]["data"].update(off=999),
            lambda b: b["stmts"][1].update(data={"tag": "tmp", "id": 0}),
            lambda b: b["stmts"][1].update(data={"tag": "op", "name": "Iop_INVALID", "args": []}),
            lambda b: b["types"].__setitem__(0, 16),
            lambda b: b["next"].update(v=U64 + 1),
            lambda b: b.update(next={"tag": "const", "w": 8, "v": 1}),
        ]:
            doc = json.loads(good)
            change(doc["blocks"][0])
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "0x100"):
                loads(json.dumps(doc))
