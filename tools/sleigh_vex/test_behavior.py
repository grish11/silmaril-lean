"""Interpret only the test IRSBs in angr. No example machine code is loaded or run."""

import json
import tempfile
import unittest
from unittest.mock import patch

import angr
import pypcode
from iced_x86 import Decoder

from . import loads, translate, translate_file
from .lower import LANGUAGE, lower, register_map
from .region import U64
from .test_translation import FIXTURES, compile_example

PC, STACK, STOP, DATA = 0x410000, 0x900000, 0x950000, 0x980000
LE = "Iend_LE"


def reg(state, name):
    return state.solver.eval_one(getattr(state.regs, name))


def memory(state, at, n):
    return state.solver.eval_one(state.memory.load(at, n), cast_to=bytes)


class Behavior(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # A dummy project provides guest state and the VEX engine. Its single
        # byte is unrelated to the examples and outside their address ranges.
        cls.project = angr.load_shellcode(b"\0", arch="amd64", load_address=0x7000000)

    def interpret(self, program, *, entry=None, contents=None, pop=8, **registers):
        start = next(iter(program.blocks)) if entry is None else entry
        s = self.project.factory.blank_state(
            addr=start, add_options={angr.options.ZERO_FILL_UNCONSTRAINED_REGISTERS}
        )
        s.regs.rsp = STACK
        s.regs.cc_op = s.regs.cc_dep1 = s.regs.cc_dep2 = s.regs.cc_ndep = 0
        s.memory.store(STACK, STOP, size=8, endness=LE)
        for at, data in (contents or {}).items():
            s.memory.store(at, data)
        for name, value in registers.items():
            setattr(s.regs, name, value)
        engine = self.project.factory.default_engine
        with patch.object(type(engine), "lift_vex", side_effect=AssertionError("unexpected relift")):
            for _ in range(400):
                successors = engine.process(s, irsb=program.blocks[s.addr])
                self.assertFalse(successors.unconstrained_successors)
                (s,) = successors.flat_successors
                if s.addr == STOP:
                    self.assertEqual(s.history.jumpkind, "Ijk_Ret")
                    self.assertEqual(reg(s, "rsp"), STACK + pop)
                    self.assertEqual(reg(s, "cc_op"), 0)
                    return s
        self.fail("step limit exceeded")

    def test_compiled_functions(self):
        with tempfile.TemporaryDirectory() as tmp:
            for opt in (0, 2):
                exe = compile_example(tmp, opt)
                adjust = loads(translate_file(exe, symbol="adjust").json)
                for x in (-(2**31), -6, -5, 0, 27, 2**31 - 1):
                    base = 0xFFFFFFF1
                    s = self.interpret(adjust, rdi=x & U64, rsi=base, rax=U64, rbp=123)
                    self.assertEqual(reg(s, "rax"), (base + (-x if x < -5 else x)) & 0xFFFFFFFF)
                    self.assertEqual(reg(s, "rbp"), 123)
                fold = translate_file(exe, symbol="fold")
                for values in ([], [0xFFFF, 7, 0x8000, 0]):
                    factor = 0x80000000000100F3
                    buf = b"".join(x.to_bytes(2, "little") for x in values)
                    s = self.interpret(
                        fold,
                        contents={DATA: b"!" + buf + b"?"},
                        rdi=DATA + 1,
                        rsi=len(values),
                        rdx=factor,
                        rbp=0xBEEF,
                    )
                    total, expected = 1, b"!"
                    for x in values:
                        total = (factor * total + x) & U64
                        expected += (total & 0xFFFF).to_bytes(2, "little")
                    self.assertEqual(reg(s, "rax"), total)
                    self.assertEqual(memory(s, DATA, len(buf) + 2), expected + b"?")
                    self.assertEqual(reg(s, "rbp"), 0xBEEF)

    def test_aliases_and_extension(self):
        # mov ah,0xab / mov al,0x42 / mov r8w,ax / mov eax,r8d / movsx rdx,ax
        p = translate(bytes.fromhex("b4ab b042 664189c0 4489c0 480fbfd0 c3"), PC)
        s = self.interpret(p, rax=U64, r8=0x123456789ABCDEF0)
        self.assertEqual(reg(s, "r8"), 0x123456789ABCAB42)
        self.assertEqual(reg(s, "rax"), 0x9ABCAB42)
        self.assertEqual(reg(s, "rdx"), 0xFFFFFFFFFFFFAB42)

    def test_flags(self):
        # add al,dil / seto bl / setb cl / setp dl / inc esi (preserves CF) / adc r8d,0
        p = translate(bytes.fromhex("4000f8 0f90c3 0f92c1 0f9ac2 ffc6 4183d000 c3"), PC)
        for x, y in [(127, 1), (255, 1), (128, 128), (128, 1), (0, 0), (255, 255)]:
            s = self.interpret(p, rax=x, rdi=y, r8=0xFFFFFFFF)
            result = (x + y) & 255
            signed = ((x + 128) % 256 - 128) + ((y + 128) % 256 - 128)
            self.assertEqual(reg(s, "al"), result)
            self.assertEqual(reg(s, "bl"), int(not -128 <= signed < 128))
            self.assertEqual(reg(s, "cl"), int(x + y >= 256))
            self.assertEqual(reg(s, "dl"), 1 - result.bit_count() % 2)
            self.assertEqual(reg(s, "r8"), 0 if x + y >= 256 else 0xFFFFFFFF)
            self.assertEqual(reg(s, "cc_dep1") & 1, int(x + y >= 256))

    def test_incoming_flags_and_shifts(self):
        # sar al,cl / setz bl. Count zero preserves incoming ZF.
        p = translate(bytes.fromhex("d2f8 0f94c3 c3"), PC)
        for count in (0, 1, 7, 8, 31, 32, 255):
            s = self.interpret(p, rax=0x81, rcx=count, cc_dep1=0x41)
            self.assertEqual(reg(s, "al"), (-127 >> (count & 31)) & 255)
            self.assertEqual(reg(s, "bl"), int(count & 31 == 0))
            if count & 31 == 0:
                self.assertEqual(reg(s, "cc_dep1"), 0x41)

    def test_wide_product(self):
        # mul rdi / setc cl
        p = translate(bytes.fromhex("48f7e7 0f92c1 c3"), PC)
        for x, y in [(7, 14), (U64, U64), (1 << 63, 3)]:
            s = self.interpret(p, rax=x, rdi=y)
            self.assertEqual(reg(s, "rax"), x * y & U64)
            self.assertEqual(reg(s, "rdx"), x * y >> 64)
            self.assertEqual(reg(s, "cl"), int(x * y > U64))

    def test_signed_overflow_and_copy_recipe(self):
        # imul rax,rdi / seto cl. angr also decodes the outgoing VEX CC recipe.
        p = translate(bytes.fromhex("480fafc7 0f90c1 c3"), PC)
        for x, y in [(-16, 17), (-(2**63), -1), (2**62, 2), (-(2**63), 1)]:
            s = self.interpret(p, rax=x & U64, rdi=y & U64, cc_dep1=0x40)
            overflow = not -(1 << 63) <= x * y < (1 << 63)
            self.assertEqual(reg(s, "rax"), x * y & U64)
            self.assertEqual(reg(s, "cl"), int(overflow))
            self.assertEqual(reg(s, "eflags") & 0x841, 0x841 if overflow else 0x40)

    def test_wide_multiply_with_signed_immediate(self):
        # imul rax,rdi,imm32. SLEIGH uses the 128-bit product for CF/OF.
        for factor in (1_000_003, -1_000_003, -(1 << 31)):
            imm = factor.to_bytes(4, "little", signed=True)
            p = translate(bytes.fromhex("4869c7") + imm + b"\xc3", PC)
            for x in (2, -7, 1 << 62):
                s = self.interpret(p, rdi=x & U64)
                product = x * factor
                self.assertEqual(reg(s, "rax"), product & U64)
                overflow = not -(1 << 63) <= product < (1 << 63)
                self.assertEqual(reg(s, "eflags") & 0x801, 0x801 if overflow else 0)

    def test_rip_relative_data(self):
        # mov [PC+256],rdi / mov eax,[PC+258] / ret 16
        p = translate(bytes.fromhex("48893df9000000 8b05f5000000 c21000"), PC)
        s = self.interpret(p, rdi=0x0123456789ABCDEF, pop=24)
        self.assertEqual(reg(s, "rax"), 0x456789AB)
        self.assertEqual(memory(s, PC + 256, 8), bytes.fromhex("efcdab8967452301"))

    def test_segment_relative_data(self):
        code = bytes.fromhex(
            "64488b042528000000 "  # mov rax,fs:[0x28]
            "65488944cff8 "  # mov gs:[rdi+rcx*8-8],rax
            "65660fb61425fcffffff "  # movzx dx,byte ptr gs:[-4]
            "64668957fc "  # mov fs:[rdi-4],dx
            "65483b042528000000 c3"  # cmp rax,gs:[0x28] / ret
        )
        p = loads(translate(code, PC).json)
        a, b = DATA, DATA + (1 << 32)
        contents = {
            a + 0x28: b"12345678",
            b + 0x28: b"ABCDEFGH",
            a - 4: b"X",
            b - 4: b"Y",
            a + 0x1B: b"....",
            b + 0x1B: b"....",
        }
        # Same code and RAM, swapped bases with identical low 32 bits.
        for fs, gs in [(a, b), (b, a)]:
            s = self.interpret(p, contents=contents, fs_const=fs, gs_const=gs, rdi=0x20, rcx=2)
            self.assertEqual(reg(s, "rax"), int.from_bytes(contents[fs + 0x28], "little"))
            self.assertEqual(memory(s, gs + 0x28, 8), contents[fs + 0x28])
            self.assertEqual(memory(s, fs + 0x1B, 4), b"." + contents[gs - 4] + b"\x00.")
            self.assertEqual(memory(s, gs + 0x1B, 4), b"....")
            self.assertTrue(reg(s, "eflags") & 0x40)  # ZF
            self.assertEqual((reg(s, "fs_const"), reg(s, "gs_const")), (fs, gs))

    def test_segment_disagreement(self):
        ctx = pypcode.Context(LANGUAGE)
        code = bytes.fromhex("64488b042528000000")  # mov rax,fs:[0x28]
        ins = Decoder(64, code, ip=PC).decode()
        # Same instruction extent, but the raw ops read absolute RAM or use GS.
        for prefix, reason in [(0x2E, "segment base plus"), (0x65, "register GS_OFFSET")]:
            ops = ctx.translate(bytes([prefix]) + code[1:], PC).ops
            with self.assertRaisesRegex(ValueError, reason):
                lower(register_map(ctx), ins, ops)

    def test_segment_read_modify_write_preserves_pcode_effects(self):
        # add dword ptr gs:[rdi],1. The pinned spec reads before and after
        # the store and omits AF. Keep those effects visible to VEX consumers.
        code = bytes.fromhex("65830701 c3")
        program = translate(code, PC)
        ops = pypcode.Context(LANGUAGE).translate(code, PC, max_instructions=1).ops
        expected = [op.opcode.name for op in ops if op.opcode.name in ("LOAD", "STORE")]
        effects = []
        for stmt in program.blocks[PC].statements:
            if stmt.tag == "Ist_Store":
                effects.append("STORE")
            elif stmt.tag == "Ist_WrTmp" and stmt.data.tag == "Iex_Load":
                effects.append("LOAD")
        self.assertGreater(expected.count("LOAD"), 1)
        self.assertEqual(effects, expected)
        s = self.interpret(program, gs_const=DATA, rdi=8, contents={DATA + 8: b"\xff" * 4})
        self.assertEqual(memory(s, DATA + 8, 4), bytes(4))
        self.assertEqual(reg(s, "cc_dep1") & 0x51, 0x41)  # CF and ZF set, AF still clear

    def test_calls_and_stack(self):
        # direct or indirect call to helper, ret. Helper reads its return address.
        for call in ("e801000000", "ffd7", "ff17"):
            back = PC + len(bytes.fromhex(call))
            p = translate(bytes.fromhex(call + "c3 488b0424 c3"), PC)
            if call == "ff17":
                s = self.interpret(p, rdi=DATA, contents={DATA: (back + 1).to_bytes(8, "little")})
            else:
                s = self.interpret(p, rdi=back + 1)
            self.assertEqual(reg(s, "rax"), back)
            self.assertEqual(memory(s, STACK - 8, 8), back.to_bytes(8, "little"))

    def test_pcode_changes_the_result(self):
        original = bytes.fromhex("b809000000 c3")
        p = translate(original, PC)
        doc = json.loads(p.json)
        ctx = pypcode.Context(LANGUAGE)
        ins = Decoder(64, original, ip=PC).decode()
        ops = list(ctx.translate(original, PC, max_instructions=1).ops)
        self.assertEqual(ops[1].opcode.name, "COPY")
        # Keep the original decoder record, address, IMark and RET. Substitute
        # just the raw COPY immediate, then feed the changed VEX through import.
        ops[1] = ctx.translate(bytes.fromhex("b82a000000"), PC).ops[1]
        doc["blocks"][0] = lower(register_map(ctx), ins, ops)
        changed = loads(json.dumps(doc))
        self.assertEqual(reg(self.interpret(p), "rax"), 9)
        self.assertEqual(reg(self.interpret(changed), "rax"), 42)

    def test_sqlite_examples(self):
        length = translate(bytes.fromhex((FIXTURES / "length.hex").read_text()), 0)
        for x in (0, 127, 128, 16384, U64):
            s = self.interpret(length, rdi=x)
            self.assertEqual(reg(s, "eax"), max(1, (x.bit_length() + 6) // 7))

        codec = translate(bytes.fromhex((FIXTURES / "codec/codec.hex").read_text()), 0)
        for x, wire in [(73, b"I"), (129, b"\x81\x01"), (16384, b"\x81\x80\x00"), (U64, b"\xff" * 9)]:
            put = self.interpret(codec, entry=192, rdi=DATA, rsi=x)
            self.assertEqual(reg(put, "eax"), len(wire))
            self.assertEqual(memory(put, DATA, len(wire)), wire)
            get = self.interpret(codec, entry=272, rdi=DATA, rsi=DATA + 16, contents={DATA: wire})
            self.assertEqual(reg(get, "eax"), len(wire))
            self.assertEqual(memory(get, DATA + 16, 8), x.to_bytes(8, "little"))
