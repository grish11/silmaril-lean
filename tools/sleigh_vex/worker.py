"""Private subprocess for bounded file parsing, SLEIGH and LibVEX validation."""

import json
import resource
import sys

from . import _REJECTED_EXIT, TranslationRejected
from .region import MAX_JSON, require, select


def distinct(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def main(mode):
    for name, limit in [
        (resource.RLIMIT_CORE, 0),
        (resource.RLIMIT_CPU, 45),
        (resource.RLIMIT_FSIZE, MAX_JSON),
        (resource.RLIMIT_AS, 1 << 30),
    ]:
        _, hard = resource.getrlimit(name)
        if hard != resource.RLIM_INFINITY:
            limit = min(limit, hard)
        resource.setrlimit(name, (limit, limit))

    require(__debug__, "PyVEX typechecking needs Python assertions enabled")
    from .sanity import check
    from .vex import decode

    data = sys.stdin.buffer.read(MAX_JSON + 1)
    require(len(data) <= MAX_JSON, "oversized input")
    if mode == "json":
        doc = json.loads(data, object_pairs_hook=distinct)
    else:
        from .lower import lift

        if mode == "file":
            code, address, offset = select(**json.loads(data))
        else:
            require(mode == "bytes", "unknown worker mode")
            code, address, offset = data[8:], int.from_bytes(data[:8], "little"), None
        try:
            doc = lift(code, address, offset)
        except TranslationRejected as exc:
            require(address <= exc.address < address + len(code), "rejection outside selection")
            json.dump([exc.address, exc.instruction, exc.reason], sys.stdout)
            sys.exit(_REJECTED_EXIT)
    decode(doc, check)
    result = json.dumps(doc, separators=(",", ":"), allow_nan=False)
    require(len(result) <= MAX_JSON, "VEX exceeds JSON limit")
    sys.stdout.write(result)


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except Exception as error:  # noqa: BLE001 - subprocess boundary, including native binding errors
        sys.exit(f"{type(error).__name__}: {error}")
