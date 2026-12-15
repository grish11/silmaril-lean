"""Rebuild each actual PyVEX block in the pinned native library. Worker only."""

import ctypes
import sys
from pathlib import Path

import pyvex
from pyvex import expr, pvc, stmt

# LibVEX uses a fixed temporary arena. No C pointer may survive between blocks.
_lib = ctypes.CDLL(str(Path(pyvex.__file__).parent / "lib/libpyvex.so"))
_clear = _lib.vexSetAllocModeTEMP_and_clear
_clear.argtypes = []
_clear.restype = None


def expression(e):
    match e:
        case expr.Const():
            return pvc.IRExpr_Const(getattr(pvc, f"IRConst_U{e.con.size}")(e.con.value))
        case expr.RdTmp():
            return pvc.IRExpr_RdTmp(e.tmp)
        case expr.Get():
            return pvc.IRExpr_Get(e.offset, getattr(pvc, e.ty))
        case expr.Load():
            return pvc.IRExpr_Load(pvc.Iend_LE, getattr(pvc, e.ty), expression(e.addr))
        case expr.ITE():
            return pvc.IRExpr_ITE(expression(e.cond), expression(e.iftrue), expression(e.iffalse))
        case expr.Unop() | expr.Binop():
            fn = pvc.IRExpr_Unop if isinstance(e, expr.Unop) else pvc.IRExpr_Binop
            return fn(getattr(pvc, e.op), *map(expression, e.args))
        case _:
            raise ValueError(f"unsupported native expression {e.tag}")


def statement(s):
    match s:
        case stmt.IMark():
            return pvc.IRStmt_IMark(s.addr, s.len, s.delta)
        case stmt.WrTmp():
            return pvc.IRStmt_WrTmp(s.tmp, expression(s.data))
        case stmt.Put():
            return pvc.IRStmt_Put(s.offset, expression(s.data))
        case stmt.Store():
            return pvc.IRStmt_Store(pvc.Iend_LE, expression(s.addr), expression(s.data))
        case stmt.Exit():
            return pvc.IRStmt_Exit(
                expression(s.guard), getattr(pvc, s.jumpkind), pvc.IRConst_U64(s.dst.value), s.offsIP
            )
        case _:
            raise ValueError(f"unsupported native statement {s.tag}")


def check(block):
    print(f"LibVEX {block.addr:#x}", file=sys.stderr, flush=True)
    _clear()
    b = pvc.emptyIRSB()
    for ty in block.tyenv.types:
        pvc.newIRTemp(b.tyenv, getattr(pvc, ty))
    for s in block.statements:
        pvc.addStmtToIRSB(b, statement(s))
    b.next = expression(block.next)
    b.jumpkind = getattr(pvc, block.jumpkind)
    b.offsIP = block.offsIP
    pvc.sanityCheckIRSB(b, b"sleigh-vex", 1, pvc.Ity_I64)
