import gzip
import hashlib
import io
from pathlib import Path
import re
import zipfile
import zlib
from unittest.mock import patch


class Stream(io.BytesIO):
    def seek(self, *args):
        raise io.UnsupportedOperation()


def make_zip(stream, wide):
    buf = Stream() if stream else io.BytesIO()
    with zipfile.ZipFile(buf, "w") as archive:
        info = zipfile.ZipInfo("a")
        info.extra = bytes.fromhex("feca02003412")
        info.comment = b"entry"
        with archive.open(info, "w", force_zip64=wide) as entry:
            entry.write(b"abc")
        if not stream:
            archive.writestr(zipfile.ZipInfo("b"), b"")
        archive.comment = b"archive"
    raw = buf.getvalue()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.read("a") == b"abc" and archive.testzip() is None
    return raw


def make_gzip():
    buf = io.BytesIO()
    with gzip.GzipFile(filename="a", mode="wb", fileobj=buf,
                       compresslevel=9, mtime=0x12345678) as member:
        member.write(b"abc")
    named = buf.getvalue()
    head = (named[:3] + b"\x1f" + named[4:10] + b"\x06\x00xy\x02\x00pq"
            + named[10:12] + b"hi\0")
    crc = (zlib.crc32(head) & 65535).to_bytes(2, "little")
    full = head + crc + named[12:]
    assert zlib.decompress(full, 31) == gzip.decompress(named) == b"abc"
    return named, full


def check(topic, name, actual):
    root = Path(__file__).resolve().parents[2] / "Silmaril/Formats"
    source = (root / topic / "Examples.lean").read_text(encoding="utf-8")
    match = re.search(rf"private def {name} : ByteArray := ⟨#\[([\d,\s]+)\]⟩", source)
    assert match, name
    expected = bytes(int(x) for x in match[1].split(","))
    assert expected == actual, name
    print(name, len(actual), hashlib.sha256(actual).hexdigest())


if __name__ == "__main__":
    check("Zip", "classic", make_zip(False, False))
    check("Zip", "stream32", make_zip(True, False))
    with patch.object(zipfile, "ZIP64_LIMIT", 2):
        check("Zip", "stream64", make_zip(True, True))
    named, full = make_gzip()
    check("Compression/Gzip/Wire", "named", named)
    check("Compression/Gzip/Wire", "allFlags", full)
