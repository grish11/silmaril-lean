"""Selection, VEX interchange and fail-closed controls. No input is executed."""

import json
import os
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import pyvex

from . import _REJECTED_EXIT, TranslationRejected, loads, translate, translate_file
from .region import MAX_BLOCKS, MAX_CODE, U64
from .replay import measure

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

    def test_kernel_path_resolution(self):
        a, b = self.exe.parent / "a", self.exe.parent / "b"
        a.mkdir()
        (b / "child").mkdir(parents=True)
        (a / "link").symlink_to("../b/child", target_is_directory=True)
        (a / "raw").write_bytes(b"\x90")
        (b / "raw").write_bytes(b"\xc3")
        (a / "elf").symlink_to(compile_example(a, 0))
        (b / "elf").symlink_to(self.exe)
        for name, options, args in [
            ("raw", {"raw": True, "address": 123}, ["--raw", "--address", "123"]),
            ("elf", {"symbol": "adjust"}, ["--symbol", "adjust"]),
        ]:
            # The worker runs in a different directory. Normalizing .. first
            # would select the valid but different file under a.
            path = os.path.join(os.path.relpath(a), "link", "..", name)
            expected = translate_file(b / name, **options).json
            self.assertEqual(translate_file(path, **options).json, expected)
            out = cli(path, *args, "--json")
            self.assertEqual(out.stdout, expected, out.stderr)
            with self.assertRaises(ValueError):
                translate_file(str(b / name) + "/", **options)
            failed = cli(path + "/", *args, "--json")
            self.assertNotEqual(failed.returncode, 0)
            self.assertEqual(failed.stdout, "")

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


class Replay(unittest.TestCase):
    def test_counts_only_whole_translations_and_located_rejections(self):
        cases = [
            ("valid", 0x8000, bytes.fromhex("90 c3")),
            ("truncated", 0x8000, bytes.fromhex("90 48")),
            ("internal", 0x8000, bytes.fromhex("90 0fbcc1")),
        ]
        with self.assertRaises(TranslationRejected) as caught:
            translate(cases[2][2], 0x8000)
        self.assertEqual(caught.exception.address, 0x8001)
        self.assertIn("CBRANCH", caught.exception.instruction)
        output = StringIO()
        with redirect_stdout(output):
            measure("original", cases)
        report = output.getvalue()
        self.assertIn("ACCEPT valid | 2 blocks", report)
        self.assertIn("REJECT truncated | 0x8001", report)
        self.assertIn("REJECT internal | 0x8001", report)
        self.assertIn("original accepted 1/3", report)
        self.assertIn("1 first rejection(s) | " + caught.exception.reason, report)

    def test_worker_status_without_a_rejection_record_invalidates_replay(self):
        for outcome in (
            subprocess.TimeoutExpired("worker", 60),
            subprocess.CompletedProcess([], -9),
            subprocess.CompletedProcess([], _REJECTED_EXIT),
        ):
            with (
                self.subTest(outcome=outcome),
                patch.object(subprocess, "run", side_effect=[outcome]),
                self.assertRaises(ValueError) as caught,
            ):
                measure("original", [("broken", 0x8000, b"\xc3")])
            self.assertNotIsInstance(caught.exception, TranslationRejected)

    def test_worker_failure_during_lowering_invalidates_replay(self):
        # Run the real worker. Fail on RET's first p-code operation, after a
        # successfully lowered NOP, with text resembling a deliberate rejection.
        inject = """
import runpy, sys
from sleigh_vex.lower import Emitter
error = (MemoryError, RuntimeError, ValueError)[int(sys.argv[2])]
def fail(self, op, last):
    raise error("0x8001 (ret): unsupported instruction")
Emitter.emit = fail
runpy.run_module("sleigh_vex.worker", run_name="__main__")
"""
        run = subprocess.run
        for i, name in enumerate(("MemoryError", "RuntimeError", "ValueError")):

            def run_worker(cmd, index=i, **options):
                return run([cmd[0], "-B", "-c", inject, cmd[-1], str(index)], **options)

            output = StringIO()
            with (
                self.subTest(name=name),
                patch.object(subprocess, "run", run_worker),
                redirect_stdout(output),
            ):
                with self.assertRaisesRegex(ValueError, f"SLEIGH 0x8001.*{name}") as caught:
                    measure("original", [("broken", 0x8000, bytes.fromhex("90 c3"))])
                self.assertNotIsInstance(caught.exception, TranslationRejected)
                self.assertEqual(output.getvalue(), "")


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
            with self.subTest(size=len(data), addr=addr), self.assertRaises(ValueError) as caught:
                translate(data, addr)
            self.assertNotIsInstance(caught.exception, TranslationRejected)

    def test_operand_size_override_on_control_transfers(self):
        pc = 0x400003
        for code in (
            "66ffd0",
            "66ff17",
            "66ffe0",
            "66ff27",
            "6666ffd0",
            "6648ff17",
            "482e66ffd0",
            "66e800000000",
            "66c3",
        ):
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, "0x400003.*operand-size"):
                translate(bytes.fromhex(code), pc)
        # A 0x66 displacement byte is not a prefix.
        blocks = translate(bytes.fromhex("ff5066 e866000000"), pc).blocks
        self.assertEqual([b.jumpkind for b in blocks.values()], ["Ijk_Call", "Ijk_Call"])

    def test_unsupported(self):
        cases = {
            "0f": "truncated",
            "b801": "truncated",
            "ebff": "inside an instruction",
            "0fbcc1": "internal p-code branch",
            "48870424": "CALLOTHER",
            "8cd8": "register DS",
            "f0480101": "prefix",
            "8ee0": "register FS",
            "8ee8": "register GS",
            "f3480faed0": "unsupported instruction",  # WRFSBASE
            "f3480faed8": "unsupported instruction",  # WRGSBASE
            "64488d00": "without a scalar RAM access",  # LEA
            "64ff10": "segment-prefixed control transfer",
            "65ff30": "every RAM access",  # PUSH also writes unsegmented stack RAM
            "6467488b00": "address-size",
            "6765488b00": "address-size",
            "67668b18": "address-size",
            "660fefc0": "unsupported instruction",
            "f4": "unsupported instruction",
            "0f05": "unsupported instruction",
            "48f7f1": "unsupported instruction",
        }
        for code, reason in cases.items():
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, "0x8001.*" + reason):
                translate(bytes.fromhex("90" + code), 0x8000)

    def test_segment_bases_are_read_only_and_full_width(self):
        for prefix, name in [("64", "fs_const"), ("65", "gs_const")]:
            with self.subTest(name=name):
                p = translate(bytes.fromhex(prefix + "488b042528000000"), 0x1000)
                off, size = p.blocks[0x1000].arch.registers[name]
                self.assertEqual(size, 8)
                doc = json.loads(p.json)
                stmts = doc["blocks"][0]["stmts"]
                self.assertEqual(stmts[1]["data"], {"tag": "get", "off": off, "w": 64})
                stmts.append({"tag": "put", "off": off, "data": {"tag": "const", "w": 64, "v": 0}})
                with self.assertRaisesRegex(ValueError, "invalid AMD64 guest access"):
                    loads(json.dumps(doc))
                stmts.pop()
                stmts[1]["data"]["w"] = 32
                with self.assertRaisesRegex(ValueError, "invalid AMD64 guest access"):
                    loads(json.dumps(doc))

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
