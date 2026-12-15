"""Offline, unproved x86-64 SLEIGH to PyVEX translation."""

import json
import os
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from .region import MAX_JSON, extent, require, uint

_REJECTED_EXIT = 65


class TranslationRejected(ValueError):
    """A deliberate rejection of an instruction or raw p-code operation."""

    def __init__(self, address, instruction, reason):
        self.address = uint(address)
        require(
            isinstance(instruction, str) and instruction and isinstance(reason, str) and reason,
            "invalid worker rejection",
        )
        self.instruction = instruction
        self.reason = reason
        super().__init__(f"{address:#x} ({instruction}): {reason}")


@dataclass(frozen=True)
class Translation:
    """Unproved translation with a checked JSON snapshot and PyVEX IRSBs keyed by VA."""

    json: str
    blocks: dict

    def listing(self):
        doc = json.loads(self.json)
        yield f"{doc['status']} | {doc['format']} | {doc['address']:#x} + {doc['size']} bytes"
        yield f"{len(self.blocks)} instructions | file offset {doc['offset']} | SHA-256 {doc['sha256']}"
        for b in doc["blocks"]:
            pc = b["addr"]
            yield f"\n{pc:#x}  {b['asm']}"
            yield str(self.blocks[pc])


def _run(mode, data):
    require(len(data) <= MAX_JSON, "input exceeds JSON limit")
    # Private regular files allow RLIMIT_FSIZE to bound native output as well.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        try:
            run = subprocess.run(
                [sys.executable, "-B", "-m", "sleigh_vex.worker", mode],
                cwd=Path(__file__).resolve().parents[1],
                input=data,
                stdout=out,
                stderr=err,
                timeout=60,
                check=False,
            )
            if run.returncode == _REJECTED_EXIT and mode != "json":
                require(0 < out.tell() <= 4096, "invalid worker rejection size")
                out.seek(0)
                rejection = json.load(out)
                require(type(rejection) is list and len(rejection) == 3, "invalid worker rejection")
                raise TranslationRejected(*rejection)
            failure = f"worker exited {run.returncode}" if run.returncode else None
        except subprocess.TimeoutExpired:
            failure = "worker exceeded 60 seconds"
        if failure:
            err.seek(max(0, err.tell() - 1024))
            detail = err.read().decode(errors="replace").strip().splitlines()
            raise ValueError(f"{failure}: {' | '.join(detail[-2:])}")
        out.seek(0)
        snapshot = out.read(MAX_JSON + 1)
    require(0 < len(snapshot) <= MAX_JSON, "invalid worker output size")
    from .vex import decode

    return Translation(snapshot.decode("ascii"), decode(json.loads(snapshot)))


def translate(code: bytes, address: int) -> Translation:
    """Translate an entire byte string, beginning exactly at address."""
    require(isinstance(code, bytes), "expected bytes")
    extent(address, len(code))
    return _run("bytes", address.to_bytes(8, "little") + code)


def translate_file(path, *, symbol=None, address=None, size=None, raw=False, offset=None) -> Translation:
    """Select a linked ELF function or file-backed VA range, or a raw slice."""
    for value in (address, size, offset):
        if value is not None:
            uint(value)
    require(symbol is None or (type(symbol) is str and 0 < len(symbol) <= 4096), "invalid symbol name")
    require(type(raw) is bool, "expected boolean raw selector")
    request = {
        # The worker changes cwd. Anchor relative paths without normalizing:
        # the kernel must traverse symlinks before ".." and see trailing "/".
        "path": os.path.join(os.getcwd(), os.fsdecode(path)),
        "symbol": symbol,
        "address": address,
        "size": size,
        "raw": raw,
        "offset": offset,
    }
    return _run("file", json.dumps(request).encode("ascii"))


def loads(snapshot: str | bytes) -> Translation:
    """Check and import VEX directly. Metadata and semantic origin are unauthenticated."""
    require(len(snapshot) <= MAX_JSON, "input exceeds JSON limit")
    return _run("json", snapshot.encode("ascii") if isinstance(snapshot, str) else snapshot)
