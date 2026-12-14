"""Optional static acceptance measurement on four pinned, already-local ELFs."""

import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
from pathlib import Path

from . import translate
from .region import elf_region, regular_file, require

ANGR = "https://github.com/angr/binaries/blob/f31965544373c0ed4e8a7d12223fceeb1bd14c2e/tests/x86_64/"
ELFTOOLS = "https://github.com/eliben/pyelftools/blob/22fc17c7635b761b1a36940b7ae3cd82ef9484b3/"

# Fixed before the first trials. Hex VA and decimal byte length, including
# functions with non-unique symbol names. Never trim a span to obtain success.
BZIP2 = """
0x3130:6 0x3190:35 0x3210:68 0x3290:33 0x3330:36 0x3420:464 0x3630:112 0x3700:34
0x38a0:57 0x3920:42 0x39d0:43 0x3d40:983 0x4190:3 0x4230:90 0x4300:103 0x4b90:907
0x5370:1815 0x5aa0:68 0x5b20:328 0x5f10:102 0x65a0:25 0x6600:262 0x6ad0:125 0x6c70:49
0x7580:141 0x79b0:644 0x7c60:563 0x8190:632 0x84a0:339 0x8760:89 0x8800:96 0x88c0:7
0x89d0:80 0x8af0:14 0x8b40:628 0xae10:65 0xdc20:735 0xdf20:845 0xf500:477 0xfbe0:305
"""

# Source, file size, file SHA-256, (symbol or VA selection, VA, byte length).
SMALL = [
    (
        ANGR + "manysum",
        6960,
        "93ed3977b88d1d079efed7654b1fbe6da91a09ec65d3dd6424b5fb4e167dba09",
        [("sum", 0x4004B6, 20), ("sumlots", 0x4004CA, 181)],
    ),
    (
        ANGR + "various_loops",
        9072,
        "2dc5eaabcddcd588ac914174bec45b0f449bc4b9949c63aa644b553585fb1feb",
        [("nullify", 0x4004ED, 41), ("for_loop", 0x400516, 49), ("symbolic_loop", 0x400706, 69)],
    ),
    (
        ELFTOOLS + "test/testfiles_for_unittests/debuglink",
        14576,
        "a6cd7e4b92c9a3db629a3a5203a58a42d001462d67a63e8105b00d6aaac08e3e",
        [(None, 0x1149, 24)],  # addNumbers in the stripped ELF
    ),
]
OPTIMIZED = [
    (
        ANGR + "decompiler/decbench_bzip2_O2_noinline",
        293680,
        "0d204fd788596a082d3146c5c5c516740928393c58dcc7f2bc658c9c59246d07",
        [(None, int(va, 16), int(n)) for va, n in (pair.split(":") for pair in BZIP2.split())],
    )
]


def regions(directory, samples):
    for source, length, digest, spans in samples:
        name = source.rsplit("/", 1)[1]
        with regular_file(directory / name) as stream:
            data = stream.read(length + 1)
        require(len(data) == length and sha256(data).hexdigest() == digest, f"file mismatch for {source}")
        for symbol, va, size in spans:
            selector = (symbol, None, None) if symbol else (None, va, size)
            # Select and translate from exactly the immutable bytes we hashed.
            addr, n, off = elf_region(BytesIO(data), length, *selector)
            require((addr, n) == (va, size), f"{name} {symbol}: unexpected function extent")
            yield f"{name} {symbol or '-'} {va:#x}+{size}", va, data[off : off + n]


def measure(group, cases):
    reasons = Counter()
    for label, va, code in cases:
        try:
            program = translate(code, va)
        except ValueError as exc:
            diagnostic = str(exc)
            # Only classify located translation rejections. Worker crashes,
            # missing dependencies and timeouts invalidate the measurement.
            if not diagnostic.startswith("worker exited 1:") or "ValueError: 0x" not in diagnostic:
                raise
            reasons[diagnostic.rsplit(": ", 1)[-1]] += 1
            print(f"REJECT {label} | {diagnostic}")
        else:
            print(f"ACCEPT {label} | {len(program.blocks)} blocks")
    print(f"{group} accepted {len(cases) - reasons.total()}/{len(cases)} | translated, unproved")
    for reason, count in reasons.most_common():
        print(f"  {count} first rejection(s) | {reason}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the four files by basename")
    args = parser.parse_args()
    try:
        small = list(regions(args.directory, SMALL))
        optimized = list(regions(args.directory, OPTIMIZED))
        require(len(small) == 6 and len(optimized) == 40, "incomplete manifest")
        measure("small", small)
        measure("bzip2", optimized)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"invalid replay: {exc}\n")


if __name__ == "__main__":
    main()
