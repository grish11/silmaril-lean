"""Physical handoff acceptance tests. Run from the repository root."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PV, VP = (HERE.parent / d for d in ("auto-pv", "auto-vp"))
SAMPLE = bytes.fromhex("0fb607 4883f800 7404 4883c009 8806 c3")
SHORT = (192, 198, 207, 216, 248, 272, 292, 543, 552)


def read(path):
    return json.loads(path.read_text())


def save(path, data):
    path.write_text(json.dumps(data))
    return path


def cli(*args, fault=False):
    p = subprocess.run(args, text=True, capture_output=True)
    if (p.returncode != 0) != fault:
        raise RuntimeError(f"{args}: exit {p.returncode}\n{p.stderr}")
    return p.stdout


def events(memory):
    return [(e["kind"], e["addr"], e["size"], e["value"]) for e in memory["events"]]


class Suite:
    def __init__(self, root, emit_only, pvp_only):
        self.root = root
        self.pvp_only = pvp_only
        self.emit_only = emit_only
        self.pv, self.vp = os.environ["PV"], os.environ["VP"]

    def handoff(self, direction, artifact, expected, folder):
        src = save(folder / (direction + "-input.json"), artifact)
        if self.emit_only:
            return
        dest = folder / (direction + "-output.json")
        py = self.vp if direction == "pvp" else self.pv
        cli(py, HERE / (direction + ".py"), src, dest, "--require-success",
            fault="error" in expected)
        actual = read(dest)
        assert actual["result"] == expected, (direction, folder, actual["result"], expected)
        assert actual["program" if direction == "pvp" else "irsbs"], "missing target listing"

    def vex(self, folder, context, starts, calls=False, fault=False):
        args = [arg for n in starts for arg in ("--start", str(n))]
        if calls:
            args += ["--calls", "--infer-resumes"]
        out = folder / "vp.json"
        cli(self.vp, VP / "lift.py", folder / "code.bin", save(folder / "context.json", context),
            out, "--require-success", *args, fault=fault)
        vp = read(out)
        self.handoff("vpv", {k: vp[k] for k in ("program", "context")}, vp["result"], folder)
        return vp["result"]

    def pair(self, name, code, starts, *, buffer=b"", rax=0, rsi=32, pc=0,
             fuel=1000, errors=None):
        folder = self.root / name
        folder.mkdir()
        image = folder / "code.bin"
        image.write_bytes(code)
        pv = json.loads(cli(self.pv, PV / "run.py", "--angr", "--require-success",
                            "--sleigh", "bin", "--pc", str(pc), "--fuel", str(fuel),
                            "--buffer", buffer.hex(), "--reg", f"rax={rax}",
                            "--reg", f"rsi={rsi}", image, fault=errors is not None))
        assert pv["angr_checked"]
        save(folder / "pv.json", pv)
        q = {k: pv["request"][k] for k in ("pc", "fuel", "layout", "regs", "memory")}
        artifact = {k: pv[k] for k in ("irsbs", "labels", "entry")}
        self.handoff("pvp", dict(artifact, request=q), pv["result"], folder)
        if self.pvp_only:
            if errors is not None:
                assert pv["result"]["error"] == errors[0]
                print(name, errors[0], flush=True)
                return
            r, m = pv["result"]["regs"]["rax"], pv["result"]["memory"]
            print(name, r, events(m), flush=True)
            return r, m
        ctx = read(VP / "context.json")
        ctx.update(pc=pc, fuel=q["fuel"], layout=q["layout"], state=q["memory"])
        ctx["guest"].update(rax=rax, rsi=rsi, rip=pc)
        result = self.vex(folder, ctx, starts, fault=errors is not None)
        if errors is not None:
            assert (pv["result"]["error"], result["error"]) == errors
            print(name, errors, flush=True)
            return
        guest, memory = result["ok"]
        assert guest["rax"] == pv["result"]["regs"]["rax"]
        assert memory == pv["result"]["memory"], name
        print(name, guest["rax"], events(memory), flush=True)
        return guest["rax"], memory

    def branch(self, sweep):
        # Only this fixed, reviewed function is executed on the CPU.
        lib = self.root / "sample.so"
        cli("gcc", "-shared", "-fPIC", HERE / "sample.S", "-o", lib)
        native = ctypes.CDLL(str(lib)).sample
        lib.unlink()
        native.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        native.restype = ctypes.c_uint64
        assert ctypes.string_at(native, len(SAMPLE)) == SAMPLE
        def oracle(x):
            buf = (ctypes.c_ubyte * 80)(*([9] * 80))
            buf[16] = x
            before = list(buf)
            n = native(ctypes.byref(buf, 16), ctypes.byref(buf, 32))
            assert [i for i in range(80) if before[i] != buf[i]] == [32]
            return n, list(buf)

        for x in (0, 1, 246, 247, 248, 255):
            n, buf = oracle(x)
            r, m = self.pair(f"byte-{x}", SAMPLE, (0, 9, 13), buffer=bytes([x]))
            assert r == n == (x + 9 if x else 0)
            assert m["bytes"] == [v if i in (16, 32) else None for i, v in enumerate(buf)]
            assert events(m) == [("load", 16, 1, x), ("store", 32, 1, buf[32])]

        if sweep:
            folder = self.root / "byte-255"
            for direction in ("pvp",) if self.pvp_only else ("pvp", "vpv"):
                for side, py in (("angr", self.pv), ("ghidra", self.vp)):
                    cli(py, HERE / "sweep.py", direction, side, folder)
                rows = read(folder / f"{direction}-angr-sweep.json")
                assert len(rows) == 256 and rows == read(folder / f"{direction}-ghidra-sweep.json")
                for x, row in enumerate(rows):
                    n, buf = oracle(x)
                    r, m = (row["regs"], row["memory"]) if direction == "pvp" else row["ok"]
                    assert r["rax"] == n and m["bytes"] == buf
                    assert events(m) == [("load", 16, 1, x), ("store", 32, 1, buf[32])]
                print(direction, "sweep: 256 matched angr, Ghidra and native AMD64", flush=True)

    def faults(self):
        self.pair("missing-successor", bytes.fromhex("eb04"), (0,),
                  errors=("badPC", {"badPC": {"pc": 6}}))
        err = {"uninitialized": {"addr": 16}}
        self.pair("uninitialized", SAMPLE, (0, 9, 13), errors=(err, {"mem": {"f": err}}))
        self.pair("zero-fuel", SAMPLE, (0, 9, 13), fuel=0, errors=("exhausted", "exhausted"))

    def complement(self):
        for x in (0, 0x123456789abcdef0, 2**64 - 1):
            r, m = self.pair(f"not-{x}", bytes.fromhex("48f7d0 c3"), (0,), rax=x)
            assert r == 2**64 - 1 - x and not events(m)

    def sqlite(self):
        code = bytes.fromhex((HERE.parent / "codec/codec.hex").read_text())
        for x in (127, 128, 300):
            encoded = bytes([x]) if x < 128 else bytes([128 | (x >> 7), x & 127])
            n, m = self.pair(f"put-{x}", code, SHORT, pc=192, rsi=x)
            assert n == len(encoded) and m["bytes"][16:16+n] == list(encoded)
            assert events(m) == [("store", 16+i, 1, encoded[i]) for i in reversed(range(n))]
            n, m = self.pair(f"get-{x}", code, SHORT, pc=272, buffer=encoded)
            assert n == len(encoded) and m["bytes"][32:40] == list(x.to_bytes(8, "little"))

            assert events(m) == [("load", 16+i, 1, v) for i, v in enumerate(encoded)] + [
                ("store", 32, 8, x)]

    def calls(self):
        code = bytes.fromhex("e801000000 c3 e801000000 c3 4883f800 7404 4883c005 c3")
        for expected in (1024, 99):
            folder = self.root / f"calls-{expected}"
            folder.mkdir()
            (folder / "code.bin").write_bytes(code)
            ctx = read(VP / "calls-context.json")
            ctx["expected"] = [expected]
            result = self.vex(folder, ctx, (0, 5, 6, 11, 12, 18, 22), True, expected != 1024)
            if expected != 1024:
                assert result == {"error": {"mismatch": {"expected": 99, "actual": 1024}}}
            else:
                s = result["ok"]
                assert not s["expected"] and s["guest"]["rax"] == 7
                assert (s["guest"]["rip"], s["guest"]["rsp"]) == (1024, 64)
                assert events(s["memory"]) == [
                    ("store", 48, 8, 5), ("store", 40, 8, 11), ("load", 40, 8, 11),
                    ("load", 48, 8, 5), ("load", 56, 8, 1024)]
            print(folder.name, result.get("error", "success"), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    cases = ("branch", "complement", "sqlite", "calls", "faults")
    parser.add_argument("--case", action="append", choices=cases)
    parser.add_argument("--sweep", action="store_true", help="replay saved code on all 256 inputs")
    parser.add_argument("--emit-only", action="store_true", help="diagnose first engines only")
    parser.add_argument("--out", type=Path, help="retain evidence in a new directory")
    parser.add_argument("--pvp-only", action="store_true", help="test SLEIGH → angr → Ghidra only")
    args = parser.parse_args()
    if args.pvp_only:
        cases = tuple(c for c in cases if c != "calls")
        if args.case and "calls" in args.case:
            parser.error("Calls requires VPV")
    if args.sweep and (args.emit_only or args.case and "branch" not in args.case):
        parser.error("--sweep requires branch handoffs")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args.out:
            root = args.out.resolve()
            root.mkdir()
        suite = Suite(root, args.emit_only, args.pvp_only)
        for case in args.case or cases:
            if case == "branch":
                suite.branch(args.sweep)
            else:
                getattr(suite, case)()
    print("Emitter checks only. No handoffs run." if args.emit_only else "Selected chain checks passed.")
