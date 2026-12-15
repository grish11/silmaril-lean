"""Translate selected x86-64 code to VEX or inspect a saved translation."""

import argparse
import sys

from . import loads, translate_file
from .region import MAX_JSON, regular_file


def number(value):
    return int(value, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--raw", action="store_true", help="select raw bytes instead of ELF")
    mode.add_argument("--read-json", action="store_true", help="validate and import saved VEX")
    selector = parser.add_mutually_exclusive_group()
    selector.add_argument("--symbol", help="defined ELF function name")
    selector.add_argument("--address", type=number, help="ELF VA or raw slice load address")
    parser.add_argument("--size", type=number, help="length in bytes (required for ELF VA)")
    parser.add_argument("--offset", type=number, help="raw slice file offset (default 0)")
    parser.add_argument("--json", action="store_true", help="write versioned VEX JSON to stdout")
    args = parser.parse_args()
    try:
        if args.read_json:
            if any(x is not None for x in (args.symbol, args.address, args.size, args.offset)):
                parser.error("--read-json takes no selector")
            with regular_file(args.path) as stream:
                program = loads(stream.read(MAX_JSON + 1))
        else:
            program = translate_file(
                args.path,
                symbol=args.symbol,
                address=args.address,
                size=args.size,
                raw=args.raw,
                offset=args.offset,
            )
        if args.json:
            sys.stdout.write(program.json)
        else:
            for line in program.listing():
                print(line)
    except (OSError, ValueError) as error:
        parser.exit(1, f"sleigh-vex: {error}\n")


if __name__ == "__main__":
    main()
