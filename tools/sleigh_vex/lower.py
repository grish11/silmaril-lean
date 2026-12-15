"""Lower sequential raw SLEIGH operations to flat AMD64 VEX, one IRSB per IMark."""

import sys
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

import pypcode
from iced_x86 import Decoder, FlowControl, Mnemonic, Register
from pyvex.expr import op_arg_types

from . import TranslationRejected
from .region import MAX_BLOCKS, MAX_STMTS, U64, extent, require, uint
from .vex import FORMAT, GPRS, IP, OPS, REG, SEGMENT_BASES, STATUS, WIDTHS

LANGUAGE = "x86:LE:64:default"
# Same language artifacts as tools/ghidra-varint/codec/regenerate.py.
SLA = "4d3ebe1ebf0b127dc5bd187979824b850fc94081e6660021e2bda834e7400504"
PSPEC = "3c3dab75a2ac0b98b0552856f690e613d661e0df7cf94d6252e5604d9821629f"
FLAGS = {"CF": 0, "PF": 2, "AF": 4, "ZF": 6, "SF": 7, "OF": 11}
SEGMENTS = {Register.FS: ("FS_OFFSET", "fs_const"), Register.GS: ("GS_OFFSET", "gs_const")}
PREFIXES = {0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3, *range(0x40, 0x50)}
SCALAR = """
ADD ADC SUB SBB NEG INC DEC MUL IMUL CMP TEST AND OR XOR NOT
SHL SHR SAL SAR ROL ROR SHLD SHRD POPCNT BSWAP BSF BSR
MOV MOVZX MOVSX MOVSXD LEA XCHG CBW CWDE CDQE CWD CDQ CQO
CLC CMC STC PUSH POP LEAVE CALL RET JMP JRCXZ LOOP LOOPE LOOPNE NOP ENDBR64
"""
CONDITIONS = ("A", "AE", "B", "BE", "E", "G", "GE", "L", "LE", "NE", "NO", "NP", "NS", "O", "P", "S")
ALLOWED = {getattr(Mnemonic, name) for name in SCALAR.split()}
ALLOWED |= {getattr(Mnemonic, prefix + cond) for prefix in ("J", "SET", "CMOV") for cond in CONDITIONS}


class _Unsupported(ValueError):
    """Deliberate input restriction, before attaching the instruction location."""


def supported(ok, reason):
    # Keep invariants, dependency checks and resource limits on the require() path.
    if not ok:
        raise _Unsupported(reason)


def k(w, value):
    return {"tag": "const", "w": w, "v": uint(value, (1 << w) - 1)}


def register_map(ctx):
    """Translate slices of SLEIGH byte storage, including AH..BH and R8B..R15B."""
    result = {}
    for name in GPRS:
        base = ctx.registers[name.upper()]
        require(base.size == 8, f"unexpected SLEIGH register {name}")
        for size in (1, 2, 4, 8):
            result[base.offset, size] = REG[name]
        if name in GPRS[:4]:
            result[base.offset + 1, 1] = REG[name] + 1
    for name in (*FLAGS, "RIP"):
        node = ctx.registers[name]
        require(node.size == (8 if name == "RIP" else 1), f"unexpected SLEIGH register {name}")
        result[node.offset, node.size] = name
    return result


@dataclass
class Wide:
    """The two halves of a 128-bit p-code unique, used for full-width multiply."""

    lo: dict
    hi: dict
    extension: str = ""


class Emitter:
    def __init__(self, registers, pc, size, asm, segment=None):
        self.registers = registers
        self.segment = segment
        self.unique = {}
        self.rip = None
        self.flags = {}
        self.types = []
        self.stmts = [{"tag": "mark", "addr": pc, "len": size, "delta": 0}]
        self.block = {
            "addr": pc,
            "asm": asm,
            "types": self.types,
            "stmts": self.stmts,
            "next": k(64, pc + size),
            "jk": "Ijk_Boring",
            "offsIP": IP,
        }

    def width(self, a):
        if isinstance(a, Wide):
            return 128
        return a["w"] if a["tag"] == "const" else self.types[a["id"]]

    def tmp(self, width, tag, **args):
        i = len(self.types)
        self.types.append(width)
        self.stmts.append({"tag": "wrTmp", "id": i, "data": dict(tag=tag, **args)})
        return {"tag": "tmp", "id": i}

    def op(self, name, *args):
        name = "Iop_" + name
        require(name in OPS, f"unsupported VEX operation {name}")
        result, signature = op_arg_types(name)
        require(tuple(f"Ity_I{self.width(a)}" for a in args) == signature, f"type mismatch in {name}")
        return self.tmp(int(result[5:]), "op", name=name, args=list(args))

    def binary(self, name, a, b):
        return self.op(f"{name}{self.width(a)}", a, b)

    def cast(self, a, w, sign="U"):
        n = self.width(a)
        if n == w:
            return a
        return self.op(f"{n}{sign if n < w else ''}to{w}", a)

    def compare(self, op, a, b, sign="U"):
        w = self.width(a)
        require(self.width(b) == w, "comparison width mismatch")
        if op in ("EQ", "NE"):
            return self.binary("Cmp" + op, a, b)
        # LibVEX only has ordered scalar comparisons at I32 and I64.
        w = max(w, 32)
        return self.op(f"Cmp{op}{w}{sign}", self.cast(a, w, sign), self.cast(b, w, sign))

    def get(self, off, w):
        return self.tmp(w, "get", off=off, w=w)

    def put(self, off, data):
        self.stmts.append({"tag": "put", "off": off, "data": data})

    def load(self, addr, w):
        require(self.width(addr) == 64 and w in WIDTHS, "unsupported RAM load width")
        return self.tmp(w, "load", addr=addr, end="Iend_LE", w=w)

    def store(self, addr, data):
        require(self.width(addr) == 64 and self.width(data) in WIDTHS, "unsupported RAM store width")
        self.stmts.append({"tag": "store", "end": "Iend_LE", "addr": addr, "data": data})

    def register(self, v):
        key = (v.offset, v.size)
        supported(key in self.registers, f"unsupported register {v.getRegisterName()} {key}")
        return self.registers[key]

    def read(self, v):
        w = 8 * v.size
        match v.space.name:
            case "const":
                supported(w in WIDTHS, f"unsupported constant width {w}")
                return k(w, v.offset)
            case "ram":
                # Direct RAM varnodes (e.g. RIP-relative MOV) denote contents.
                return self.load(k(64, v.offset), w)
            case "unique":
                require(v.offset in self.unique, f"uninitialized unique {v.offset:#x}")
                a = self.unique[v.offset]
                require(self.width(a) == w, "partial unique read")
                return a
            case "register":
                if self.segment and v.size == 8 and v.getRegisterName() == self.segment[0]:
                    return self.get(SEGMENT_BASES[self.segment[1]], 64)
                r = self.register(v)
                if r == "RIP":
                    require(self.rip is not None, "unexpected read of incoming RIP")
                    return self.rip
                if r in FLAGS:
                    if r in self.flags:
                        return self.flags[r]
                    word = self.get(REG["cc_dep1"], 64)
                    bit = self.op("Shr64", word, k(8, FLAGS[r]))
                    return self.op("And8", self.cast(bit, 8), k(8, 1))
                return self.get(r, w)
            case _:
                raise _Unsupported(f"unsupported input space {v.space.name}")

    def write(self, v, a):
        require(self.width(a) == v.size * 8, "p-code output width mismatch")
        match v.space.name:
            case "ram":
                self.store(k(64, v.offset), a)
            case "unique":
                # A partial overwrite invalidates every aliased old value.
                for off, old in list(self.unique.items()):
                    if off < v.offset + v.size and v.offset < off + self.width(old) // 8:
                        del self.unique[off]
                self.unique[v.offset] = a
            case "register":
                r = self.register(v)
                if r == "RIP":
                    self.rip = a
                elif r in FLAGS:
                    self.flags[r] = a
                else:
                    # SLEIGH emits the separate zero extension for a 32-bit GPR write.
                    self.put(r, a)
            case _:
                raise _Unsupported(f"unsupported output space {v.space.name}")

    def flush(self):
        if not self.flags:
            return
        mask = sum(1 << FLAGS[f] for f in self.flags)
        word = self.op("And64", self.get(REG["cc_dep1"], 64), k(64, U64 ^ mask))
        for f, a in self.flags.items():
            bit = self.op("And8", a, k(8, 1))
            part = self.op("Shl64", self.cast(bit, 64), k(8, FLAGS[f]))
            word = self.op("Or64", word, part)
        self.put(REG["cc_dep1"], word)
        for name in ("cc_op", "cc_dep2", "cc_ndep"):
            self.put(REG[name], k(64, 0))
        self.flags.clear()

    def shift(self, op, a, count):
        # P-code defines overshifts. Keep even the unselected VEX shift in range.
        w = self.width(a)
        small = self.compare("LT", count, k(self.width(count), w))
        bounded = self.op("And8", self.cast(count, 8), k(8, w - 1))
        shifted = self.binary(op, a, bounded)
        fill = self.binary("Sar", a, k(8, w - 1)) if op == "Sar" else k(w, 0)
        return self.tmp(w, "ite", c=small, t=shifted, f=fill)

    def popcount(self, a, w):
        # Sum adjacent bit fields in parallel, then sum all eight byte counts.
        x = self.cast(a, 64)
        for bits, mask in [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0F0F0F0F0F0F0F0F)]:
            lo = self.op("And64", x, k(64, mask))
            hi = self.op("And64", self.op("Shr64", x, k(8, bits)), k(64, mask))
            x = self.op("Add64", lo, hi)
        x = self.op("Mul64", x, k(64, 0x0101010101010101))
        return self.cast(self.op("Shr64", x, k(8, 56)), w)

    def unary(self, name, a, w):
        n = self.width(a)
        match name:
            case "COPY":
                return a
            case "INT_ZEXT" | "INT_SEXT":
                require(n < w, "invalid extension")
                sign = "S" if name == "INT_SEXT" else "U"
                if w == 128:
                    # IMUL r64, r/m64, imm32 extends the immediate directly to 128 bits.
                    a = self.cast(a, 64, sign)
                    hi = self.op("Sar64", a, k(8, 63)) if sign == "S" else k(64, 0)
                    return Wide(a, hi, sign)
                return self.cast(a, w, sign)
            case "INT_NEGATE":
                return self.op(f"Not{n}", a)
            case "INT_2COMP":
                return self.binary("Sub", k(n, 0), a)
            case "BOOL_NEGATE":
                return self.cast(self.compare("EQ", a, k(8, 0)), 8)
            case "POPCOUNT":
                return self.popcount(a, w)
            case _:
                raise _Unsupported(f"unsupported unary op {name}")

    def arithmetic(self, name, a, b, w):
        n = self.width(a)
        if name == "SUBPIECE":
            require(b["tag"] == "const" and b["v"] * 8 + w <= n, "invalid SUBPIECE")
            if isinstance(a, Wide):
                supported(w == 64 and b["v"] in (0, 8), "unsupported wide SUBPIECE")
                return a.hi if b["v"] else a.lo
            return self.cast(self.binary("Shr", a, k(8, b["v"] * 8)), w)
        if isinstance(a, Wide) and isinstance(b, Wide):
            if name == "INT_MULT" and a.extension and a.extension == b.extension:
                product = self.op("Mull" + a.extension + "64", a.lo, b.lo)
                return Wide(self.op("128to64", product), self.op("128HIto64", product))
            if name == "INT_NOTEQUAL":
                lo = self.cast(self.compare("NE", a.lo, b.lo), 8)
                hi = self.cast(self.compare("NE", a.hi, b.hi), 8)
                return self.op("Or8", lo, hi)
            raise _Unsupported(f"unsupported wide op {name}")
        shifts = {"INT_LEFT": "Shl", "INT_RIGHT": "Shr", "INT_SRIGHT": "Sar"}
        if name in shifts:
            return self.shift(shifts[name], a, b)
        basic = {
            "INT_ADD": "Add",
            "INT_SUB": "Sub",
            "INT_MULT": "Mul",
            "INT_AND": "And",
            "INT_OR": "Or",
            "INT_XOR": "Xor",
        }
        if name in basic:
            return self.binary(basic[name], a, b)
        if name in ("BOOL_AND", "BOOL_OR", "BOOL_XOR"):
            return self.op(name[5:].title() + "8", a, b)
        cmp = {
            "INT_EQUAL": "EQ",
            "INT_NOTEQUAL": "NE",
            "INT_LESS": "LT",
            "INT_SLESS": "LT",
            "INT_LESSEQUAL": "LE",
            "INT_SLESSEQUAL": "LE",
        }
        if name in cmp:
            bit = self.compare(cmp[name], a, b, "S" if name.startswith("INT_S") else "U")
        elif name == "INT_CARRY":
            bit = self.compare("LT", self.binary("Add", a, b), a)
        elif name in ("INT_SCARRY", "INT_SBORROW"):
            # Addition overflows when both signs differ from the result.
            # Subtraction overflows when a differs in sign from both b and the result.
            add = name == "INT_SCARRY"
            result = self.binary("Add" if add else "Sub", a, b)
            x = self.binary("Xor", a, result)
            y = self.binary("Xor", b, result if add else a)
            bit = self.compare("LT", self.binary("And", x, y), k(n, 0), "S")
        else:
            raise _Unsupported(f"unsupported binary op {name}")
        return self.cast(bit, 8)

    def emit(self, op, last):
        name, args, out = op.opcode.name, op.inputs, op.output
        if name in ("LOAD", "STORE"):
            space, addr, *rest = args
            supported(
                space.space.name == "const" and space.getSpaceFromConst().name == "ram",
                "unsupported memory space",
            )
            address = self.read(addr)
            if name == "STORE":
                require(out is None and len(rest) == 1, "malformed store")
                self.store(address, self.read(rest[0]))
            else:
                require(out is not None and not rest, "malformed load")
                self.write(out, self.load(address, 8 * out.size))
        elif name in ("BRANCH", "CBRANCH", "CALL", "BRANCHIND", "CALLIND", "RETURN"):
            target, *rest = args
            require(out is None, "unexpected control output")
            if name in ("BRANCH", "CBRANCH", "CALL"):
                supported(
                    target.space.name == "ram" and target.size == 8,
                    "internal p-code branch or non-RAM direct target",
                )
                nxt = k(64, target.offset)
            else:
                nxt = self.read(target)
                require(self.width(nxt) == 64, "expected 64-bit indirect target")
            if name == "CBRANCH":
                (cond,) = rest
                guard = self.compare("NE", self.read(cond), k(8, 0))
                self.flush()
                self.stmts.append(
                    {"tag": "exit", "guard": guard, "dst": nxt["v"], "jk": "Ijk_Boring", "offsIP": IP}
                )
            else:
                require(last and not rest, "nonterminal or malformed control transfer")
                self.block["next"] = nxt
                if name in ("CALL", "CALLIND"):
                    self.block["jk"] = "Ijk_Call"
                elif name == "RETURN":
                    self.block["jk"] = "Ijk_Ret"
        else:
            supported(name != "CALLOTHER", f"unsupported op {name}")
            require(out is not None and name != "IMARK", f"unexpected op {name}")
            w = 8 * out.size
            if len(args) == 1:
                value = self.unary(name, self.read(args[0]), w)
            elif len(args) == 2:
                value = self.arithmetic(name, self.read(args[0]), self.read(args[1]), w)
            else:
                raise _Unsupported(f"unsupported op {name}")
            self.write(out, value)


def check_segment_memory(stmts, off):
    """Require actual RAM accesses via the decoded segment's GET + effective address."""
    defs = [s["data"] for s in stmts if s["tag"] == "wrTmp"]

    def rhs(atom):
        return defs[atom["id"]] if atom["tag"] == "tmp" else atom

    base = {"tag": "get", "off": off, "w": 64}
    accesses = [e for e in defs if e["tag"] == "load"] + [s for s in stmts if s["tag"] == "store"]
    require(accesses, "segment override without a scalar RAM access")
    for access in accesses:
        addr = rhs(access["addr"])
        require(
            addr.get("name") == "Iop_Add64" and sum(rhs(a) == base for a in addr["args"]) == 1,
            "expected segment base plus effective address for every RAM access",
        )


def lower(registers, ins, ops):
    """Lower actual raw ops. The independent decoder only gates acceptance."""
    require(1 <= len(ops) <= 256 and ops[0].opcode.name == "IMARK", "expected one marked instruction")
    (span,) = ops[0].inputs
    require(
        ops[0].output is None and span.space.name == "ram" and span.offset == ins.ip and span.size == ins.len,
        "SLEIGH and decoder disagree on instruction extent",
    )
    require(len(ops) > 1 or ins.mnemonic in (Mnemonic.NOP, Mnemonic.ENDBR64), "missing instruction semantics")
    segment = SEGMENTS.get(ins.segment_prefix)
    if segment:
        supported(ins.flow_control == FlowControl.NEXT, "unsupported segment-prefixed control transfer")
        require(segment[1] in SEGMENT_BASES, f"missing 64-bit AMD64 {segment[1]}")
    e = Emitter(registers, ins.ip, ins.len, str(ins), segment)
    for i, op in enumerate(ops[1:], 1):
        try:
            e.emit(op, i == len(ops) - 1)
        except _Unsupported as error:
            raise TranslationRejected(ins.ip, f"{ins}, op {i} {op.opcode.name}", str(error)) from error
    e.flush()
    if segment:
        check_segment_memory(e.stmts, SEGMENT_BASES[segment[1]])
    require(e.rip is None or e.block["next"] == e.rip, "unconsumed RIP write")

    # In addition to extent, check direct targets and control kinds independently.
    # SLEIGH models CALL to the very next PC as a stack push followed by BRANCH.
    terminal = ops[-1].opcode.name
    expected = {
        FlowControl.CALL: "BRANCH" if ins.near_branch_target == ins.next_ip else "CALL",
        FlowControl.INDIRECT_CALL: "CALLIND",
        FlowControl.CONDITIONAL_BRANCH: "CBRANCH",
        FlowControl.UNCONDITIONAL_BRANCH: "BRANCH",
        FlowControl.INDIRECT_BRANCH: "BRANCHIND",
        FlowControl.RETURN: "RETURN",
    }
    if ins.flow_control != FlowControl.NEXT:
        require(terminal == expected.get(ins.flow_control), "control transfer disagreement")
        if terminal in ("BRANCH", "CBRANCH", "CALL"):
            require(ops[-1].inputs[0].offset == ins.near_branch_target, "branch target disagreement")
    else:
        require(
            e.block["next"] == k(64, ins.next_ip) and e.block["jk"] == "Ijk_Boring",
            "unexpected control transfer",
        )
    return e.block


def lift(code, address, offset):
    extent(address, len(code))
    require(pypcode.__version__ == "3.3.3", "expected pypcode 3.3.3")
    language = pypcode.ArchLanguage.from_id(LANGUAGE)
    for path, digest in [(language.slafile_path, SLA), (language.pspec_path, PSPEC)]:
        require(sha256(Path(path).read_bytes()).hexdigest() == digest, f"unexpected {LANGUAGE} spec")
    ctx = pypcode.Context(language)
    registers = register_map(ctx)
    blocks = []
    count = 0
    for ins in Decoder(64, code, ip=address):
        print(f"SLEIGH {ins.ip:#x}", file=sys.stderr, flush=True)
        try:
            require(len(blocks) < MAX_BLOCKS, "too many instructions")
            supported(not ins.is_invalid, "invalid or truncated x86-64 instruction")
            supported(ins.mnemonic in ALLOWED and not ins.is_privileged, "unsupported instruction")
            supported(
                not (
                    ins.has_lock_prefix
                    or ins.has_repne_prefix
                    or ins.has_rep_prefix
                    or ins.is_call_far_indirect
                    or ins.is_jmp_far_indirect
                ),
                "unsupported prefix or far transfer",
            )
            start = ins.ip - address
            data = code[start : start + ins.len]
            for byte in data:
                if byte not in PREFIXES:
                    break
                # SLEIGH can sign-extend a 32-bit EA or change an absolute
                # indirect CALL to next PC + low 16 bits despite a matching IMark.
                supported(byte != 0x67, "unsupported address-size override")
                supported(
                    byte != 0x66 or ins.flow_control == FlowControl.NEXT,
                    "unsupported operand-size override on control transfer",
                )
            try:
                raw = ctx.translate(data, base_address=ins.ip, max_instructions=1)
            except (pypcode.BadDataError, pypcode.UnimplError) as error:
                raise _Unsupported(f"{type(error).__name__}: {error}") from error
            block = lower(registers, ins, raw.ops)
            count += len(block["stmts"])
            require(count <= MAX_STMTS, "too many VEX statements")
            blocks.append(block)
        except _Unsupported as error:
            raise TranslationRejected(ins.ip, str(ins), str(error)) from error
    return {
        "format": FORMAT,
        "status": STATUS,
        "address": address,
        "size": len(code),
        "offset": offset,
        "sha256": sha256(code).hexdigest(),
        "blocks": blocks,
    }
