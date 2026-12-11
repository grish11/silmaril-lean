"""Independent test peer for the CLI's private pipes. No adapter imports."""
import json
import os
from pathlib import Path
import struct
import sys
import zlib


def blob(name, raw, packed=None, **override):
    packed = raw if packed is None else packed
    h = dict(name=name, mode=33152, mtime=0, size=len(raw), tag="blob", target=None,
             raw=len(raw), packed=len(packed))
    h.update(override)
    return json.dumps(h, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode() + b"\n" + raw + packed


def snapshot(*rows):
    body = b"".join(rows)
    return struct.pack(">II", len(rows), len(body)) + body


def send(data):
    sys.stdout.buffer.write(data)
    sys.stdout.buffer.flush()


def removal(req):
    assert req["edit"]
    send(snapshot(blob("a", b"x"), blob("b", b"y")) + snapshot())
    assert json.loads(input()) == dict(erase=["a"], put=[], write=[])
    send(snapshot(blob("b", b"z")))
    Path("received").write_text(input())


def update(req, fault):
    def rows(names, bad=None):
        frames = []
        for name in names:
            raw = name.encode() * 200
            packed = zlib.compress(raw, 1 if bad == "encoding" and name == "a" else 6)
            frames.append(blob(name, raw, packed, mtime=int(bad == "metadata" and name == "z")))
        return snapshot(*frames)

    assert req["edit"] and req["adds"] and req["sources"] == ["a"]
    send(rows("z") + rows("a"))
    assert json.loads(input()) == dict(erase=[], put=[["a", True]], write=[])
    send(rows({"order": "za", "duplicate": "aaz", "missing": "a"}.get(fault, "az"), fault))
    Path("received").write_text(input())


def source(req, fault):
    assert not req["edit"] and req["adds"] and req["sources"] == ["z", "a"]
    z = blob("z", b"\n\x00\xff")
    a = blob("a", b"")
    good = snapshot(z, a)
    wire = {
        "short-envelope": good[:7],
        "short-body": good[:-1],
        "too-many": struct.pack(">II", 1025, 0),
        "too-large": struct.pack(">II", 0, 64 * 1024 * 1024 + 1),
        "too-few": snapshot(z + a),
        "absent-frame": struct.pack(">I", 3) + good[4:],
        "suffix": snapshot(z, a + b"!"),
        "partial-raw": snapshot(z, blob("a", b"abc")[:-4]),
        "partial-packed": snapshot(z, blob("a", b"abc")[:-1]),
        "no-lf": snapshot(z, a[:-1]),
        "header-limit": snapshot(z, b" " * 32769 + a),
        "bad-json": snapshot(z, b"{\n"),
        "bad-utf8": snapshot(z, a.replace(b'"a"', b'"\xff"')),
        "missing-field": snapshot(z, a.replace(b',"target":null', b'')),
        "unknown-field": snapshot(z, b'{"extra":1,' + a[1:]),
        "repeated-field": snapshot(z, b'{"mode":33152,' + a[1:]),
        "negative": snapshot(z, a.replace(b'"raw":0', b'"raw":-1')),
        "huge": snapshot(z, a.replace(b'"packed":0', b'"packed":18446744073709551616')),
        "wrong-size": snapshot(z, blob("a", b"x", size=7)),
        "bad-mode": snapshot(z, blob("a", b"x", mode=0)),
        "bad-tag": snapshot(z, blob("a", b"", tag="file")),
        "target": snapshot(z, blob("a", b"", target="z")),
        "hidden-data": snapshot(z, blob("a", b"x", tag="null", mode=16832, size=0)),
        "wrong-codec": snapshot(z, blob("a", b"x" * 200, zlib.compress(b"y" * 200))),
        "duplicate": snapshot(z, a, a),
        "duplicate-child": snapshot(blob("z", b"", tag="null", mode=16832),
                                    blob("z/a", b"x"), blob("z/a", b"y"), a),
        "unrequested": snapshot(z, a, blob("b", b"")),
        "reversed": snapshot(a, z),
        "missing-root": snapshot(z),
        "extra-output": good + b"x",
        "good": good,
    }[fault]
    send(snapshot() + wire)
    if fault in ("good", "extra-output"):
        assert json.loads(input()) == dict(erase=[], put=[], write=[])


req = json.loads(input())
if not req["adds"]:
    removal(req)
elif req["edit"]:
    update(req, os.environ["FAULT"])
else:
    source(req, os.environ["FAULT"])
