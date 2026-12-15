"""File-backed code selection. Addresses are link-time VAs, never host pointers."""

import os
import stat
from contextlib import contextmanager

from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection

MAX_FILE = 256 << 20
MAX_CODE = 16 << 10
MAX_BLOCKS = 4096
MAX_STMTS = 150_000
MAX_JSON = 32 << 20
U64 = (1 << 64) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def uint(value, maximum=U64):
    require(type(value) is int and 0 <= value <= maximum, f"expected integer in [0, {maximum}]")
    return value


def extent(address, size):
    uint(address)
    require(0 < uint(size, MAX_CODE), "empty code region")
    require(address + size <= U64, f"{address:#x}: fallthrough overflows uint64")
    return address + size


@contextmanager
def regular_file(path):
    # At open, avoid waiting on a FIFO before we can check the descriptor.
    with open(path, "rb", opener=lambda p, flags: os.open(p, flags | os.O_NONBLOCK)) as stream:
        info = os.fstat(stream.fileno())
        require(
            stat.S_ISREG(info.st_mode) and info.st_size <= MAX_FILE,
            f"expected regular file of at most {MAX_FILE} bytes",
        )
        yield stream


def function(elf, name, length):
    require(
        elf["e_shentsize"] == 64
        and 0 < elf["e_shnum"] <= 8192
        and 64 <= elf["e_shoff"] <= length - 64 * elf["e_shnum"],
        "missing or invalid section table, use VA and size for stripped code",
    )
    matches = set()
    remaining = 500_000
    for table in elf.iter_sections():
        if not isinstance(table, SymbolTableSection):
            continue
        remaining -= table.num_symbols()
        require(
            remaining >= 0
            and table["sh_entsize"] == 24
            and table["sh_size"] % 24 == 0
            and table["sh_offset"] + table["sh_size"] <= length,
            "invalid or oversized symbol table",
        )
        strings = table.stringtable
        require(strings["sh_offset"] + strings["sh_size"] <= length, "invalid string table")
        for sym in table.iter_symbols():
            idx = sym["st_shndx"]
            if sym.name != name or sym["st_info"]["type"] != "STT_FUNC" or idx == "SHN_UNDEF":
                continue
            require(sym["st_name"] + len(name.encode()) < strings["sh_size"], "invalid symbol name extent")
            require(type(idx) is int and 0 < idx < elf["e_shnum"], "expected a section-defined function")
            matches.add((sym["st_value"], sym["st_size"], idx))
    require(len(matches) == 1, f"expected one defined STT_FUNC {name!r}, found {len(matches)}")
    address, size, idx = matches.pop()
    require(size != 0, "function has zero size, specify VA and size")
    sec = elf.get_section(idx)
    delta = address - sec["sh_addr"]
    require(
        sec["sh_type"] == "SHT_PROGBITS"
        and sec["sh_flags"] & 6 == 6
        and delta >= 0
        and delta + size <= sec["sh_size"]
        and sec["sh_offset"] + sec["sh_size"] <= length,
        f"{address:#x}: function outside allocated executable section",
    )
    return address, size, sec["sh_offset"] + delta


def elf_region(stream, length, symbol, address, size):
    elf = ELFFile(stream)
    require(
        elf.elfclass == 64
        and elf.little_endian
        and elf["e_machine"] == "EM_X86_64"
        and elf["e_type"] in ("ET_EXEC", "ET_DYN"),
        "expected linked x86-64 LE ELF64",
    )
    require(
        elf["e_version"] == "EV_CURRENT"
        and elf["e_ident"]["EI_VERSION"] == "EV_CURRENT"
        and elf["e_ehsize"] == 64
        and elf["e_phentsize"] == 56
        and 0 < elf["e_phnum"] <= 4096
        and 64 <= elf["e_phoff"] <= length - 56 * elf["e_phnum"],
        "invalid ELF program header table",
    )

    section_offset = None
    if symbol is not None:
        require(address is None and size is None, "choose symbol OR address and size")
        address, size, section_offset = function(elf, symbol, length)
    require(address is not None and size is not None, "ELF selection needs symbol or address and size")
    end = extent(address, size)
    mappings = []
    for seg in elf.iter_segments(type="PT_LOAD"):
        va, mem, backed = seg["p_vaddr"], seg["p_memsz"], seg["p_filesz"]
        require(
            backed <= mem and va + mem <= U64 + 1 and seg["p_offset"] + backed <= length,
            f"{va:#x}: invalid PT_LOAD bounds",
        )
        if mem and va < end and address < va + mem:
            require(
                seg["p_flags"] & 1 and va <= address and end <= va + backed,
                f"{address:#x}: need a single file-backed executable PT_LOAD",
            )
            mappings.append(seg["p_offset"] + address - va)
    require(len(mappings) == 1, f"{address:#x}: missing or overlapping PT_LOAD mappings")
    require(
        section_offset is None or section_offset == mappings[0],
        f"{address:#x}: symbol section and segment offsets disagree",
    )
    return address, size, mappings[0]


def select(path, *, raw, symbol, address, size, offset):
    with regular_file(path) as stream:
        length = os.fstat(stream.fileno()).st_size
        if raw:
            require(address is not None and symbol is None, "raw data needs address and no symbol")
            offset = 0 if offset is None else uint(offset, length)
            size = length - offset if size is None else size
            extent(address, size)
        else:
            require(offset is None, "file offset requires raw mode")
            address, size, offset = elf_region(stream, length, symbol, address, size)
        stream.seek(offset)
        code = stream.read(size)
        require(len(code) == size, f"{address:#x}: short file at offset {offset:#x}")
        return code, address, offset
