"""Reproduce the pinned AMD64 call/return lift in the upstream replay environment."""
import contextlib
import hashlib
import io
from pathlib import Path

def render():
    from export_vex import check_packages, render_block
    import archinfo, pyvex

    check_packages()
    print("""module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex
""")
    for name, addr, code in [("direct",4096,"e8fb0f0000"),("indirect",8192,"ffd0"),
                             ("inner",12288,"c3"),("outer",8194,"c3"),("rootRet",4101,"c3")]:
        b = pyvex.IRSB(bytes.fromhex(code), addr, archinfo.ArchAMD64(), opt_level=1)
        print(f"-- {addr:#x}: {code}")
        print("\n".join(render_block(name,b)))

out = io.StringIO()
with contextlib.redirect_stdout(out):
    render()
data = out.getvalue().encode()
fixture = Path("Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Calls/Lifted.lean")
if data != fixture.read_bytes().split(b"-- End generated blocks")[0]:
    raise SystemExit("Calls lift differs")
print("Calls lift SHA-256", hashlib.sha256(data).hexdigest())
