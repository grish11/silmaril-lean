"""The flat integer subset of the varint bridge's tagged VEX JSON vocabulary."""

import re

import archinfo
import pyvex
from pyvex import const, expr, stmt

from .region import MAX_BLOCKS, MAX_FILE, MAX_STMTS, extent, require, uint

ARCH = archinfo.ArchAMD64()
require(pyvex.__version__ == archinfo.__version__ == "9.2.179", "expected PyVEX and archinfo 9.2.179")
IP = ARCH.ip_offset
FORMAT = "silmaril.sleigh-vex.amd64.copy.v1"
STATUS = "translated, unproved"
WIDTHS = (8, 16, 32, 64)
GPRS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + [f"r{i}" for i in range(8, 16)]
CC = ("cc_op", "cc_dep1", "cc_dep2", "cc_ndep")
REG = {name: ARCH.registers[name][0] for name in GPRS + list(CC)}
ACCESS = {(REG[r], w) for r in GPRS for w in WIDTHS}
ACCESS |= {(REG[r] + 1, 8) for r in GPRS[:4]} | {(REG[r], 64) for r in CC}
# VEX's 64-bit base fields are distinct from the 16-bit segment selectors.
SEGMENT_BASES = {
    name: ARCH.registers[name][0]
    for name in ("fs_const", "gs_const")
    if name in ARCH.registers and ARCH.registers[name][1] == 8
}
READ_ACCESS = ACCESS | {(off, 64) for off in SEGMENT_BASES.values()}

# Never send arbitrary operation names from JSON to the native type tables.
OPS = {
    f"Iop_{op}{w}"
    for w in WIDTHS
    for op in ("Add", "Sub", "Mul", "And", "Or", "Xor", "Not", "Shl", "Shr", "Sar", "CmpEQ", "CmpNE")
}
OPS |= {f"Iop_Cmp{op}{w}{s}" for op in ("LT", "LE") for w in (32, 64) for s in "US"}
OPS |= {f"Iop_{a}{s}to{b}" for a in WIDTHS for b in WIDTHS if a < b for s in "US"}
OPS |= {f"Iop_{a}to{b}" for a in WIDTHS for b in WIDTHS if a > b}
OPS |= {"Iop_1Uto8", "Iop_MullS64", "Iop_MullU64", "Iop_128to64", "Iop_128HIto64"}


def fields(obj, names):
    require(type(obj) is dict and obj.keys() == set(names.split()), f"expected fields {names}")


def ty(w):
    require(uint(w) in (1, *WIDTHS, 128), "invalid integer width")
    return f"Ity_I{w}"


def guest(off, w, *, read=False):
    allowed = READ_ACCESS if read else ACCESS
    require((uint(off), uint(w)) in allowed, f"invalid AMD64 guest access at {off} width {w}")
    return off


def decode_block(b):
    fields(b, "addr asm types stmts next jk offsIP")
    pc = uint(b["addr"])
    require(
        b["jk"] in ("Ijk_Boring", "Ijk_Call", "Ijk_Ret") and uint(b["offsIP"]) == IP,
        "invalid jump kind or IP offset",
    )
    require(
        isinstance(b["asm"], str) and 0 < len(b["asm"]) <= 200 and b["asm"].isprintable(),
        "invalid disassembly",
    )
    require(
        type(b["types"]) is list and type(b["stmts"]) is list and len(b["types"]) < len(b["stmts"]) <= 2048,
        "invalid block size",
    )
    env = pyvex.block.IRTypeEnv(ARCH, list(map(ty, b["types"])))
    defined = 0

    def atom(e, width=None):
        if e["tag"] == "tmp":
            fields(e, "tag id")
            require(uint(e["id"]) < defined, "temporary read before definition")
            a = expr.RdTmp(e["id"])
        else:
            fields(e, "tag w v")
            w = uint(e["w"])
            require(e["tag"] == "const" and w in (1, *WIDTHS), "expected integer atom")
            a = expr.Const(getattr(const, f"U{w}")(uint(e["v"], (1 << w) - 1)))
        require(width is None or a.result_size(env) == width, f"expected I{width} atom")
        return a

    def rhs(e):
        match e["tag"]:
            case "get":
                fields(e, "tag off w")
                return expr.Get(guest(e["off"], e["w"], read=True), ty(e["w"]))
            case "load":
                fields(e, "tag end w addr")
                require(e["end"] == "Iend_LE" and e["w"] in WIDTHS, "invalid load")
                return expr.Load(e["end"], ty(e["w"]), atom(e["addr"], 64))
            case "ite":
                fields(e, "tag c t f")
                # PyVEX constructor order differs from IRExpr_ITE in C.
                return expr.ITE(atom(e["c"], 1), atom(e["f"]), atom(e["t"]))
            case "op":
                fields(e, "tag name args")
                name, args = e["name"], e["args"]
                require(name in OPS and type(args) is list, "unsupported VEX op")
                _, signature = expr.op_arg_types(name)
                require(len(args) == len(signature), f"arity of {name}")
                ctor = expr.Unop if len(args) == 1 else expr.Binop
                return ctor(name, list(map(atom, args)))
            case _:
                return atom(e)

    m = b["stmts"][0]
    fields(m, "tag addr len delta")
    require(
        m["tag"] == "mark" and uint(m["addr"]) == pc and uint(m["delta"]) == 0 and 1 <= uint(m["len"]) <= 15,
        "invalid IMark",
    )
    statements = [stmt.IMark(pc, m["len"], 0)]
    for s in b["stmts"][1:]:
        match s["tag"]:
            case "wrTmp":
                fields(s, "tag id data")
                require(uint(s["id"]) == defined < len(env.types), "non-sequential SSA definition")
                statements.append(stmt.WrTmp(defined, rhs(s["data"])))
                defined += 1
            case "put":
                fields(s, "tag off data")
                a = atom(s["data"])
                if s["off"] in (REG["cc_op"], REG["cc_ndep"], REG["cc_dep2"]):
                    require(isinstance(a, expr.Const) and a.con.value == 0, "expected CC_OP_COPY")
                statements.append(stmt.Put(a, guest(s["off"], a.result_size(env))))
            case "store":
                fields(s, "tag end addr data")
                a = atom(s["data"])
                require(s["end"] == "Iend_LE" and a.result_size(env) in WIDTHS, "invalid store")
                statements.append(stmt.Store(atom(s["addr"], 64), a, s["end"]))
            case "exit":
                fields(s, "tag guard dst jk offsIP")
                require(s["jk"] == "Ijk_Boring" and uint(s["offsIP"]) == IP, "invalid exit")
                statements.append(stmt.Exit(atom(s["guard"], 1), const.U64(uint(s["dst"])), s["jk"], IP))
            case _:
                raise ValueError("unsupported VEX statement")
    require(defined == len(env.types), "undefined temporary")
    nxt = atom(b["next"], 64)
    block = pyvex.IRSB.empty_block(ARCH, pc, statements=statements, nxt=nxt, tyenv=env, jumpkind=b["jk"])
    if isinstance(nxt, expr.Const):
        block.default_exit_target = nxt.con.value
    require(block.typecheck(), "PyVEX typecheck failed")
    return block


def decode(doc, check=None):
    fields(doc, "format status address size offset sha256 blocks")
    require(doc["format"] == FORMAT and doc["status"] == STATUS, "wrong format or status")
    require(re.fullmatch("[0-9a-f]{64}", doc["sha256"]), "invalid code digest")
    pc = start = doc["address"]
    end = extent(pc, doc["size"])
    if doc["offset"] is not None:
        uint(doc["offset"], MAX_FILE - doc["size"])
    require(type(doc["blocks"]) is list and 0 < len(doc["blocks"]) <= MAX_BLOCKS, "invalid block count")
    blocks = {}
    count = 0
    for b in doc["blocks"]:
        try:
            require(b["addr"] == pc and pc < end, "overlapping or gapped code")
            count += len(b["stmts"])
            require(count <= MAX_STMTS, "too many VEX statements")
            block = decode_block(b)
            if check is not None:
                check(block)
            blocks[pc] = block
            pc += block.size
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError(f"{pc:#x}: {error}") from error
    require(pc == end, f"{pc:#x}: blocks do not cover code extent")
    for pc, block in blocks.items():
        for dst in block.constant_jump_targets:
            require(
                not start <= dst < end or dst in blocks, f"{pc:#x}: target {dst:#x} inside an instruction"
            )
    return blocks
